module
public import BHPT.PathChestCutCalibrate
public import BHPT.PathChestActualDegree

@[expose] public section

/-! An undirected diagonal edge contributes twice to the degree
sum on its own bank; a crossing edge contributes once on each
bank. The isolated special label is excluded from both sums. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Wire Engine

variable {v : Nat} (c : Fin v→Bool)

def markDegree (x : Fin v) (k : Bool) (e : Edge v) : Rat :=
  if ((c e.low==c e.high)==k) then
    (if x=e.low then 1 else 0)+(if x=e.high then 1 else 0) else 0

theorem degree_from_edges (H : Graph v) (x : Fin v) (k : Bool) :
    (amount c x k H:Rat)=(H.edges.map (markDegree c x k)).sum := by
  rw [amount_count]
  generalize H.edges = A
  induction A with
  | nil => rfl
  | cons e L ih =>
    unfold others sideGood at ih ⊢
    by_cases p : x=e.low
    · subst x
      cases a : ((c e.low==c e.high)==k) <;>
        simp only [List.filterMap_cons,ite_true,List.filter_cons,List.map_cons,List.sum_cons,
          markDegree,a,e.low_ne_high,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,
          Bool.false_eq_true,ite_false] <;> grind only
    by_cases r : x=e.high
    · subst x
      have q : (c e.high==c e.low)=(c e.low==c e.high) := by cases c e.high <;> cases c e.low <;> rfl
      cases a : ((c e.low==c e.high)==k) <;>
        simp only [List.filterMap_cons,p,ite_true,List.filter_cons,List.map_cons,List.sum_cons,
          markDegree,q,a,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,
          Bool.false_eq_true,ite_false] <;> grind only
    simp [p,r,ih,markDegree,Rat.add_zero,Rat.zero_add]

variable {b : Nat} {L : SideLayout b} {s : Fin (hostOrder b)→Bool}
  (sl : ∀ i,s (L.left.toFun i)=false) (sr : ∀ i,s (L.right.toFun i)=true)

include sl sr in
theorem active_marker (a : Bool) {y : Fin (hostOrder b)} (live : y≠L.special) :
    ((List.finRange b).map fun i => if FStock.named L a i = y then (1:Rat) else 0).sum =
      if s y=a then 1 else 0 := by
  by_cases hy : s y=a
  · obtain ⟨j,hj⟩ : ∃ j,FStock.named L a j=y := by
      rcases L.exhaustive y with e|⟨i,rfl⟩|⟨i,rfl⟩
      · exact False.elim (live e)
      · rw [sl] at hy; rw [←hy]; exact ⟨i,rfl⟩
      · rw [sr] at hy; rw [←hy]; exact ⟨i,rfl⟩
    have eq (i) : FStock.named L a i=y ↔ i=j :=
      ⟨fun p => (FStock.embed L a).injective (p.trans hj.symm),fun p => p.symm ▸ hj⟩
    simp only [eq,hy,ite_true]
    have h := sum_filter_as_ite (List.finRange b) (fun i => i==j) (fun _ => (1:Rat))
    rw [List.filter_beq,(List.nodup_finRange _).count_of_mem (List.mem_finRange j)] at h
    simpa [Rat.add_zero] using h.symm
  · have no (i) : FStock.named L a i≠y := fun e => hy (e ▸ named_colour sl sr a i)
    simp only [no,ite_false,hy,rat_sum_const,Rat.mul_zero]

end BHPT.PathCase.StageG
