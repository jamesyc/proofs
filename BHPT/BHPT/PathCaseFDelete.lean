module
public import BHPT.PathCaseRunCompose
public import BHPT.BinaryLocalReads
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! The deterministic exit budget for Stage F. Each incomplete
guest of J1 uses a physical label at most once across its true
paths. Consequently it pays at most two edges there even when
the label was an old prescribed endpoint or a correction site. -/

namespace BHPT.PathCase
open TerminalMoments

private theorem count_or_le (W : List α) (p q : α→Bool) :
    W.countP (fun a => p a||q a)≤W.countP p+W.countP q := by
  induction W with
  | nil => simp
  | cons a W ih =>
    cases h : p a <;> cases k : q a <;> simp [h,k] <;> omega

namespace Run
variable {v k : Nat} {G : Graph v} (R : Run G k)

def visits (x : Fin v) : Bool :=
  (List.finRange (k+1)).any fun i => R.site i==x

theorem visits_iff (x : Fin v) : R.visits x=true ↔ ∃ i,R.site i=x := by
  simp [visits,List.any_eq_true]

theorem incidence_le_two (x : Fin v) : edgeIncidence x R.edges≤2 := by
  let p (i : Fin k) := x==R.site i.castSucc
  let q (i : Fin k) := x==R.site i.succ
  have each (i : Fin k) : Graph.incident x (R.edge i)= (p i||q i) := by
    apply Bool.eq_iff_iff.mpr
    rcases R.edge_ends i with h|h <;> simp [Graph.incident,p,q,h,or_comm]
  unfold edgeIncidence Run.edges
  rw [List.filter_map,List.length_map,←List.countP_eq_length_filter]
  change (List.finRange k).countP (fun i => Graph.incident x (R.edge i))≤_
  simp only [each]
  refine Nat.le_trans (count_or_le _ p q) (show (List.finRange k).countP p+(List.finRange k).countP q≤1+1 from Nat.add_le_add ?_ ?_)
  · rw [List.countP_eq_length_filter]
    apply singleton_count_by_unique _ (List.nodup_finRange _)
    intro a b _ _ ha hb
    have e := R.inj ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb))
    exact Fin.ext (congrArg (fun t : Fin (k+1) => t.val) e)
  · rw [List.countP_eq_length_filter]
    apply singleton_count_by_unique _ (List.nodup_finRange _)
    intro a b _ _ ha hb
    have e := R.inj ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb))
    apply Fin.ext
    have v := congrArg Fin.val e
    change a.val+1=b.val+1 at v
    omega

theorem incidence_zero_of_away (x : Fin v) (h : R.visits x=false) :
    edgeIncidence x R.edges=0 := by
  unfold edgeIncidence Run.edges
  have b : ∀ i, Graph.incident x (R.edge i)=false := by
    intro i
    cases p : Graph.incident x (R.edge i)
    · rfl
    · have q : x=(R.edge i).low ∨ x=(R.edge i).high := decide_eq_true_eq.mp p
      have fit : ∃ t,R.site t=x := by
        rcases R.edge_ends i with g|g <;> rcases q with u|u
        · exact ⟨i.castSucc,g.1.symm.trans u.symm⟩
        · exact ⟨i.succ,g.2.symm.trans u.symm⟩
        · exact ⟨i.succ,g.1.symm.trans u.symm⟩
        · exact ⟨i.castSucc,g.2.symm.trans u.symm⟩
      rw [(R.visits_iff x).mpr fit] at h
      exact False.elim (Bool.noConfusion h)
  rw [List.filter_map]
  have q : (fun i => Graph.incident x (R.edge i))=(fun _ : Fin k => false) := funext b
  change ((List.finRange k).filter (fun i => Graph.incident x (R.edge i)) |>.map R.edge).length=0
  simp [q]

end Run

structure FRoute (G : Graph v) (g : Nat) where
  guest : Fin g
  length : Nat
  run : Run G length

namespace FRoute
variable {v g : Nat} {G : Graph v}

def separate (A B : FRoute G g) : Prop :=
  ∀ x, A.guest=B.guest → A.run.visits x=true → B.run.visits x=true → False

def usage (U : List (FRoute G g)) : List (Edge v) := U.flatMap (fun a => a.run.edges)

private theorem guest_keys (U : List (FRoute G g)) (H : U.Pairwise separate) (x : Fin v) :
    ((U.filter fun a => a.run.visits x).map guest).Nodup := by
  induction U with
  | nil => simp
  | cons a U ih =>
    have d := List.pairwise_cons.mp H
    have e := ih d.2
    cases h : a.run.visits x
    · simpa [h] using e
    · rw [List.filter_cons,h]
      simp only [ite_true,List.map_cons,List.nodup_cons]
      refine ⟨?_,e⟩
      intro m
      obtain ⟨u,hu,hg⟩ := List.mem_map.mp m
      have m := List.mem_filter.mp hu
      exact d.1 u m.1 x hg.symm h m.2

private theorem bound_by_supp (U : List (FRoute G g)) (x : Fin v) :
    edgeIncidence x (usage U) ≤ 2*(U.filter fun a => a.run.visits x).length := by
  induction U with
  | nil => simp [usage,edgeIncidence]
  | cons a U ih =>
    rw [usage,List.flatMap_cons,edgeIncidence_append,List.filter_cons]
    have e := a.run.incidence_le_two x
    change edgeIncidence x (usage U)≤_ at ih
    cases z : a.run.visits x
    · have q := a.run.incidence_zero_of_away x z
      change edgeIncidence x (a.run.edges)+edgeIncidence x (usage U)≤_
      simpa [z,q] using ih
    · simp only [ite_true,List.length_cons,Nat.mul_succ]
      change edgeIncidence x a.run.edges+edgeIncidence x (usage U)≤_
      omega

/-- All subsequent full-host tests can charge a uniform deterministic
bound without any post-selection independence or ratio estimate. -/
theorem damage (U : List (FRoute G g)) (H : U.Pairwise separate) (x : Fin v) :
    edgeIncidence x (usage U)≤2*g := by
  have nd := guest_keys U H x
  have b := nd.length_le_of_subset (show ((U.filter fun a => a.run.visits x).map guest)⊆
    List.finRange g from fun _ _ => List.mem_finRange _)
  rw [List.length_map,List.length_finRange] at b
  exact Nat.le_trans (bound_by_supp U x) (Nat.mul_le_mul_left 2 b)

end FRoute
end BHPT.PathCase
