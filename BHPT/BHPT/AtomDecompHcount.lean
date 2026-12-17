module
public import BHPT.AtomDecompHpool

@[expose] public section

/-! The path debit and endpoint debit are separate integer quantities.
Their sum is small even at the worst permitted exact integer quota. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase

variable {n g c K w l j u : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}

def debit {B : (i : Fin g)→BarePacking (F i)} (C : Plans B) :=
  Series (fun i => (C i).removed.length)

def tipsDue {B : (i : Fin g)→BarePacking (F i)} (C : Plans B) :=
  2*Series (fun i => (C i).count)

namespace Groups

variable (J : Groups g)

def supply := J.first.length*J.rows.length + J.second.length*J.second.length +
    J.third.length*J.rows.length

def paths := 11*(J.first.length*J.rows.length) + 11*(J.second.length*J.second.length) +
    7*(J.third.length*J.rows.length)

theorem sum_blocks (f : Fin g→Nat) (a b d : Nat)
    (e1 : ∀ i∈J.first,f i=a) (e2 : ∀ i∈J.second,f i=b)
    (e3 : ∀ i∈J.third,f i=d) (z : ∀ i,i∉J.rows→f i=0) :
    Series f=J.first.length*a+J.second.length*b+J.third.length*d := by
  let O := (List.finRange g).filter fun i => decide (i∉J.rows)
  have unique : (J.rows++O).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨J.distinct,(List.nodup_finRange _).filter _,fun _ m _ h e =>
      (of_decide_eq_true (List.mem_filter.mp h).2) (e ▸ m)⟩
  have p : (J.rows++O).Perm (List.finRange g) := by
    apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange _)).mpr
    intro i
    simp [O]
    exact Classical.em _
  have cost := (p.map f).sum_nat.symm
  have flat (L : List (Fin g)) (v : Nat) (h : ∀ i∈L,f i=v) :
      (L.map f).sum=L.length*v := by
    rw [List.map_congr_left (g:=fun _ => v) h,DegreeLedger.sum_map_const,Nat.mul_comm]
  have off := flat O 0 (fun i m => z i (of_decide_eq_true (List.mem_filter.mp m).2))
  rw [←SmallCore.mass_finRange]
  unfold SmallCore.mass
  rw [cost,List.map_append,List.sum_append,off,Nat.mul_zero,Nat.add_zero,rows,
    List.map_append,List.sum_append,List.map_append,List.sum_append,
    flat _ _ e1,flat _ _ e2,flat _ _ e3]

theorem jobs : Series J.amount=J.supply :=
  J.sum_blocks J.amount _ _ _ (fun _ h => (J.in_first h).1)
    (fun _ h => (J.in_second h).1) (fun _ h => (J.in_third h).1)
    (fun _ m => Nat.eq_zero_of_not_pos (fun p => m (J.active p)))

theorem edge_sum : Series (fun i => J.amount i*(J.shape i).length) = J.paths := by
  let f := fun i => J.amount i*(J.shape i).length
  have e : Series f=J.first.length*(J.rows.length*11)+
      J.second.length*(J.second.length*11)+J.third.length*(J.rows.length*7) := by
    apply J.sum_blocks
    · intro i hi
      simp only [f,(J.in_first hi).1,(J.in_first hi).2,CropKind.length]
    · intro i hi
      simp only [f,(J.in_second hi).1,(J.in_second hi).2,CropKind.length]
    · intro i hi
      simp only [f,(J.in_third hi).1,(J.in_third hi).2,CropKind.length]
    · intro i hi
      have u := Nat.eq_zero_of_not_pos (fun p => hi (J.active p))
      simp [f,u]
  change Series f=_
  rw [e,paths]
  ac_rfl

theorem cheap : J.paths+2*J.supply≤13*J.supply := by
  unfold paths supply
  omega

end Groups

namespace Deck
variable (L : Deck P c n j u)
variable {J : Groups g} {C : Plans L.source}

theorem Quotas.counts (h : L.Quotas J C) :
    debit C=J.paths ∧ tipsDue C=2*J.supply := by
  have costs (i) : (C i).removed.length=J.amount i*(J.shape i).length := by
    rw [CropPlan.removed_length]
    have e := funext (fun a => congrArg CropKind.length ((h i).2 a))
    rw [e,series_flat,(h i).1]
  exact ⟨(congrArg Series (funext costs)).trans J.edge_sum,
    congrArg (fun k => 2*k) ((congrArg Series (funext (fun i => (h i).1))).trans J.jobs)⟩

theorem normal_room (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)
    (small : 32768*c*j≤hostOrder n)
    {bad} (use : L.Use bad J) (counts : L.Quotas J C)
    (S : Program L.batch K w l (hostOrder n)) (high : 2≤baseCut w K (hostOrder n)) :
    2*(debit C+tipsDue C) ≤ hostBudget n-S.D.pinMass := by
  have u : Series J.amount≤g*j := by
    rw [←series_flat g j]
    exact series_le _ _ (fun i => Nat.le_trans (J.max_amount i) (Nat.le_of_eq use.2.1))
  have v : 32768*c*(g*j)≤6*hostBudget n := by
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left g small) (group_cost s)
  have d : 26*(g*j)≤bareStock F P := by
    have bound := Nat.le_trans v (Nat.mul_le_mul_left 6 stock)
    rw [←Nat.mul_assoc 6,←Nat.mul_assoc 6 162] at bound
    by_cases pc : 0<c
    · apply Nat.le_of_mul_le_mul_left _ pc
      rw [Nat.mul_left_comm]
      rw [Nat.mul_assoc,Nat.mul_assoc (6*162)] at bound
      omega
    · have b := s.positive
      rw [show c=0 by omega,Nat.mul_zero,Nat.zero_mul] at stock
      unfold hostBudget hostOrder at stock
      have hn : 0<n*(2*n+1) := Nat.mul_pos b (by omega)
      omega
  rw [J.jobs] at u
  obtain ⟨p,e⟩ := Quotas.counts L counts
  rw [p,e]
  have := S.pin_and_bare s P high
  have f := J.cheap
  omega

end Deck
end BHPT.AtomPrep.Parity
