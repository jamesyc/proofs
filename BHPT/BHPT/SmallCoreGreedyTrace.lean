module
public import BHPT.SmallCoreOwnerCandidates

@[expose] public section

/-! A chronological, actual least-load placement ledger. Eligibility
may change at every entered step; no independence or fixed masks are
assumed by the load reconstruction. -/
namespace BHPT.SmallCore.RegularGreedy

structure Move (q : Nat) where
  host : Fin q
  weight : Nat
  allowed : List (Fin q)

variable {q : Nat}

def update (state : Fin q→Nat) (step : Move q) (x : Fin q) : Nat :=
  state x+if x=step.host then step.weight else 0

def final (state : Fin q→Nat) (L : List (Move q)) : Fin q→Nat := L.foldl update state

def weight (L : List (Move q)) : Nat := mass L Move.weight

inductive Legal : (Fin q→Nat)→List (Move q)→Prop
  | done (state) : Legal state []
  | step (state) (e) (L) :
      e.host∈e.allowed →
      (∀ a∈e.allowed,state e.host≤state a) →
      Legal (update state e) L →
      Legal state (e::L)

theorem update_mono (S : Fin q→Nat) (e : Move q) (x : Fin q) : S x≤update S e x := by
  unfold update
  omega

theorem final_mono (S : Fin q→Nat) (L : List (Move q)) (x : Fin q) : S x≤final S L x := by
  induction L generalizing S with
  | nil => exact Nat.le_refl _
  | cons e L ih => exact Nat.le_trans (update_mono S e x) (ih (update S e))

theorem final_append (S : Fin q→Nat) (P T : List (Move q)) :
    final S (P++T)=final (final S P) T := List.foldl_append

theorem Legal.cut {S : Fin q→Nat} {P T : List (Move q)} (trace : Legal S (P++T)) :
    Legal S P ∧ Legal (final S P) T := by
  induction P generalizing S with
  | nil => exact ⟨.done _,trace⟩
  | cons e P ih =>
    cases trace with
    | step _ _ _ here least rest =>
      obtain ⟨front,back⟩ := ih rest
      exact ⟨.step _ _ _ here least front,back⟩

def allowedAt (x : Fin q) (e : Move q) : Bool := decide (x∈e.allowed)

theorem allowedAt_iff (x : Fin q) (e : Move q) : allowedAt x e=true↔x∈e.allowed :=
  Iff.of_eq decide_eq_true_eq

theorem total_update (S : Fin q→Nat) (e : Move q) :
    mass (List.finRange q) (update S e)=mass (List.finRange q) S+e.weight := by
  let C := List.finRange q
  have d : (fun x => if x=e.host then e.weight else 0) =
      fun x => mass (bucket [e] Move.host x) Move.weight := by
    funext x
    by_cases h : x=e.host
    · subst x; simp [bucket,mass]
    · have no : e.host≠x := fun eq => h eq.symm
      simp [h,no,bucket,mass]
  unfold update
  rw [mass_add,d,mass_weighted_bucket C (List.nodup_finRange _) [e] Move.host Move.weight]
  change _ = mass C S+_
  simp [C,mass]

theorem total_final (S : Fin q→Nat) (L : List (Move q)) :
    mass (List.finRange q) (final S L)=mass (List.finRange q) S+weight L := by
  induction L generalizing S with
  | nil => simp [final,weight,mass]
  | cons e L ih =>
    change mass (List.finRange q) (final (update S e) L)=
      mass (List.finRange q) S+(e.weight+weight L)
    rw [ih,total_update,Nat.add_assoc]

/-- Recipients of the marked placements were chosen at pre-load
at most c. This fact is about each actual entered state. -/
def LiveCeiling (ok : Move q→Bool) (c : Nat) : (Fin q→Nat)→List (Move q)→Prop
  | _, [] => True
  | S,e::L => (ok e=true→S e.host≤c) ∧ LiveCeiling ok c (update S e) L

theorem direct_ceiling {S : Fin q→Nat} {L : List (Move q)} (law : Legal S L)
    (x : Fin q) : LiveCeiling (allowedAt x) (final S L x) S L := by
  induction law with
  | done => trivial
  | step S e L here min rest ih =>
    exact ⟨(fun allow => Nat.le_trans (min x ((allowedAt_iff x e).mp allow))
      (Nat.le_trans (update_mono S e x) (final_mono (update S e) L x))),ih⟩

def sees (W : List (Fin q)) (e : Move q) : Bool :=
  e.allowed.any fun x => decide (x∈W)

theorem sees_iff (W : List (Fin q)) (e : Move q) :
    sees W e=true ↔ ∃ x∈e.allowed,x∈W := by simp [sees,List.any_eq_true]

/-- If all witness hosts had load at most c by the end of a
prefix, each prefix step seeing any witness charged a host below c. -/
theorem witness_ceiling {S : Fin q→Nat} {L : List (Move q)} (law : Legal S L)
    (W : List (Fin q)) (c : Nat) (atEnd : ∀ x∈W, final S L x≤c) :
    LiveCeiling (sees W) c S L := by
  induction law with
  | done => trivial
  | step S e L here min rest ih =>
    refine ⟨?_,ih atEnd⟩
    intro ok
    obtain ⟨x,xm,inW⟩ := (sees_iff W e).mp ok
    exact Nat.le_trans (min x xm) (Nat.le_trans (update_mono S e x)
      (Nat.le_trans (final_mono (update S e) L x) (atEnd x inW)))

theorem Legal.lastRecipient {S : Fin q→Nat} {L : List (Move q)} (law : Legal S L)
    (x : Fin q) (grew : S x<final S L x) :
    ∃ e∈L,e.host=x ∧ ∀ y∈e.allowed, final S L x≤final S L y+e.weight := by
  induction law with
  | done => exact False.elim (Nat.lt_irrefl _ grew)
  | step S e L here min rest ih =>
    by_cases tail : update S e x<final (update S e) L x
    · obtain ⟨m,mm,mx,cap⟩ := ih tail
      exact ⟨m,List.mem_cons_of_mem _ mm,mx,cap⟩
    · have same : update S e x=final (update S e) L x :=
        Nat.le_antisymm (final_mono (update S e) L x) (by omega)
      have host : e.host=x := by
        by_cases eq : x=e.host
        · exact eq.symm
        · change S x<final (update S e) L x at grew
          simp only [update,eq,ite_false,Nat.add_zero] at same
          omega
      refine ⟨e,List.mem_cons_self,host,?_⟩
      intro y ym
      have old := min y ym
      have later := Nat.le_trans (update_mono S e y) (final_mono (update S e) L y)
      change final (update S e) L x≤final (update S e) L y+e.weight
      rw [←same]
      rw [host] at old
      simpa [update,host] using Nat.add_le_add_right (Nat.le_trans old later) e.weight

end BHPT.SmallCore.RegularGreedy
