module
public import BHPT.AtomDecompPsources

@[expose] public section

/-! Fixed original costs. Taking the minimum between a whole-row
tree bound and actual vertex incidences avoids both a K multiplier
on the guest total and a low-cut multiplier on one attachment. -/
namespace BHPT.AtomPrep
open Decomp

namespace Tariff

theorem debit {α β : Type} {L : List α} (d : L.Nodup)
    (J : List β) (R : α→β→Prop)
    (f : α→Nat) (u : β→Nat) (ex : ∀ a∈L,∃ b∈J,R a b)
    (one : ∀ a∈L,∀ c∈L,∀ b∈J,R a b→R c b→a=c)
    (cap : ∀ a∈L,∀ b∈J,R a b→f a≤u b) :
    (L.map f).sum≤(J.map u).sum := by
  classical
  cases L with
  | nil => exact Nat.zero_le _
  | cons a L =>
    let V := a::L
    let v (x : α) := if m : x∈V then Classical.choose (ex x m)
      else Classical.choose (ex a (List.mem_cons_self ..))
    have good (x) (m : x∈V) : v x∈J ∧ R x (v x) := by
      simp only [v,dite_eq_left m]
      exact Classical.choose_spec (ex x m)
    exact inject d J v f u (fun x m => (good x m).1)
      (fun x m y n t => one x m y n _ (good x m).1 (good x m).2 (t.symm ▸ (good y n).2))
      (fun x m => cap _ m _ (good x m).1 (good x m).2)

theorem nodup_le {α : Type} {L J : List α} (d : L.Nodup) (s : L⊆J) (f : α→Nat) :
    (L.map f).sum≤(J.map f).sum :=
  inject d J id f f (fun _ h => s h) (fun _ _ _ _ e => e) (fun _ _ => Nat.le_refl _)

end Tariff

namespace AtomDecomposition
variable {g K w N v : Nat} {F : Family g} {L : Fin g→Nat}
    (D : AtomDecomposition F K)

noncomputable def allowance (i) (a : Fin D.jobs.length) :=
  min (5*K) (((D.chamber i a).map fun x => 1+(F i).graph.degree x).sum)

theorem chamber_nodup {i a} (m : a∈D.atGuest i) : (D.chamber i a).Nodup := by
  obtain ⟨A,e⟩ := D.within (mem_vertices.mp m)
  rw [D.chamber_eq e]
  exact A.freeDistinct

theorem chamber_pos {i a} (m : a∈D.atGuest i) : 0<(D.chamber i a).length := by
  obtain ⟨A,e⟩ := D.within (mem_vertices.mp m)
  rw [D.chamber_eq e]
  exact A.positive

theorem allowance_small (i a) : D.allowance i a≤5*K := Nat.min_le_left _ _

theorem allowance_actual (R : D.Expansion)
    (label : (j : Fin g)→Fin (F j).order→Fin v) (slot : Fin g→Fin v→Bool) (edge : Edge v→Bool)
    {i a} (m : a∈D.atGuest i) :
    (R.table label slot edge a).rowWeight ≤ D.allowance i a :=
  Nat.le_min.mpr ⟨R.small_row label slot edge a,R.chamber_debit label slot edge m⟩

theorem allowance_mono (U : AtomDecomposition F K) {i a b} (m : a∈D.atGuest i)
    (sub : D.chamber i a⊆U.chamber i b) : D.allowance i a≤U.allowance i b :=
  Nat.le_min_of_le_of_le (D.allowance_small _ _) (Nat.le_trans (Nat.min_le_right _ _) (Tariff.nodup_le (D.chamber_nodup m) sub _))

theorem allowance_total (B : D.Costed w N L) (i) :
    ((D.atGuest i).map (D.allowance i)).sum≤(F i).order+2*(F i).size := by
  have h := Tariff.image_le (nd (D.here i)) (List.finRange (F i).order)
    (D.chamber i) (fun x => 1+(F i).graph.degree x) (D.allowance i)
    (fun _ _ _ _ => List.mem_finRange _) (fun _ m => D.chamber_nodup m)
    (fun _ m _ n _ => B.identify (mem_vertices.mp m) (mem_vertices.mp n))
    (fun _ _ => Nat.min_le_right _ _)
  rw [Graph.sum_map_add,DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange,
      (F i).graph.degree_sum _ (List.nodup_finRange _)
      (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)] at h
  exact h

noncomputable def sourceCost (i) :=
  Tariff.issue (D.atGuest i) (D.allowance i) (D.gates i)

theorem sourceFormula (i p) :
    D.sourceCost i p =
      (((D.atGuest i).filter fun a => decide (p∈D.gates i a)).map (D.allowance i)).sum := by
  unfold sourceCost Tariff.issue
  rw [Tariff.filter]
  exact congrArg List.sum (List.map_congr_left (fun a _ => by
    rw [AnchorTopology.Sound.count_once _ (D.gates_nodup i a)]
    by_cases h : p∈D.gates i a <;> simp [h]))

theorem source_total (B : D.Costed w N L) (i) :
    ((D i).anchors.map (D.sourceCost i)).sum ≤ 2*((F i).order+2*(F i).size) :=
  Nat.le_trans (Tariff.width _ (B.anchors i) _ _ _ (fun _ _ _ m => (B.anchor m).1)
    _ (fun a _ => D.gates_two i a)) (Nat.mul_le_mul_left _ (D.allowance_total B i))

theorem source_degree (B : D.Costed w N L) (i p) :
    D.sourceCost i p ≤ 5*K*(F i).graph.degree p := by
  rw [D.sourceFormula]
  let V := (D.atGuest i).filter fun a => decide (p∈D.gates i a)
  have s : V⊆vertices fun a => p∈D.gates i a :=
    fun _ m => mem_vertices.mpr (of_decide_eq_true (List.mem_filter.mp m).2)
  have n : V.Nodup := (nd _).filter _
  exact Nat.le_trans (sum_bounded V _ _ (fun a _ => D.allowance_small i a))
    (Nat.mul_le_mul_left _ (Nat.le_trans (n.length_le_of_subset s) (B.gate_count i p)))

theorem source_zero (B : D.Costed w N L) (i p)
    (off : p∉(D i).anchors ∨ p∈(D i).hubs) : D.sourceCost i p=0 := by
  rw [D.sourceFormula]
  have e : ((D.atGuest i).filter fun a => decide (p∈D.gates i a))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a h
    have m := B.anchor (i:=i) (a:=a) (p:=p) (of_decide_eq_true (List.mem_filter.mp h).2)
    exact off.elim (fun bad => bad m.1) m.2
  rw [e]; rfl

end AtomDecomposition
end BHPT.AtomPrep
