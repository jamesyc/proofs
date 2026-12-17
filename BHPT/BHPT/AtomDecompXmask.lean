module
public import BHPT.AtomDecompXsplit
public import BHPT.AtomBulkFinishShadow

@[expose] public section

/-! The precise host masks for earlier and later contacts differ:
only the latter need the extra forbidden palette. Both are covered
by the ordinary enlarged ball for the row/column upper estimates. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge Binary Nibble BulkPattern
variable {g K v r : Nat} {F : Family g} {D : AtomDecomposition F K}
    (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    {home : Fin g→Fin v→Prop} (Q : BulkGround home r)

def nearAt (x y : Fin v) := decide (y∈Q.banned (.inl x))

noncomputable def beforeHit (home : Fin g→Fin v→Prop) (r : Nat) (X : Trace v) (u : Fin v) :=
  X.any fun y => decide (y∈bulkBallHosts home r (.inl u))

def afterHit (X : Trace v) (u : Fin v) := X.any (nearAt Q u)

noncomputable def lostBy (a : Fin D.jobs.length) (X : Trace v) : Bool :=
  (R.prior label a).any (beforeHit home r X) ||
    (R.following label a).any (afterHit Q X)

theorem lostBy_false (a : Fin D.jobs.length) (X : Trace v) :
    R.lostBy label Q a X=false ↔
      priorFar home r (R.prior label a) X ∧ Q.later (R.rooted label s e a) X := by
  simp only [lostBy,Bool.or_eq_false_iff]
  constructor
  · rintro ⟨first,last⟩
    constructor
    · intro u m y w hit
      have n : beforeHit home r X u=true := List.any_eq_true.mpr
        ⟨y,w,decide_eq_true (in_bulk_ball.mpr hit)⟩
      have t : (R.prior label a).any (beforeHit home r X)=true := List.any_eq_true.mpr ⟨u,m,n⟩
      rw [first] at t; cases t
    · intro j ne y t hit
      let u := (R.table label s e a).anchor j
      have m : u∈R.following label a := (R.mem_following label s e a u).mpr ⟨j,ne,rfl⟩
      have n : afterHit Q X u=true := List.any_eq_true.mpr ⟨y,t,decide_eq_true hit⟩
      have k : (R.following label a).any (afterHit Q X)=true := List.any_eq_true.mpr ⟨u,m,n⟩
      rw [last] at k; cases k
  · rintro ⟨first,last⟩
    constructor
    · apply Bool.eq_false_iff.mpr
      intro m
      obtain ⟨u,w,n⟩ := List.any_eq_true.mp m
      obtain ⟨y,t,hit⟩ := List.any_eq_true.mp n
      exact first u w _ t (in_bulk_ball.mp (of_decide_eq_true hit))
    · apply Bool.eq_false_iff.mpr
      intro m
      obtain ⟨u,w,n⟩ := List.any_eq_true.mp m
      obtain ⟨j,ne,rfl⟩ := (R.mem_following label s e ..).mp w
      obtain ⟨y,t,hit⟩ := List.any_eq_true.mp n
      exact last j ne y t (of_decide_eq_true hit)

theorem lostBy_true (a : Fin D.jobs.length) (X : Trace v) :
    R.lostBy label Q a X=true ↔
      ¬(priorFar home r (R.prior label a) X ∧ Q.later (R.rooted label s e a) X) := by
  rw [←R.lostBy_false label s e]
  cases R.lostBy label Q a X <;> simp

theorem lostBy_upper (a : Fin D.jobs.length) (X : Trace v)
    (h : R.lostBy label Q a X=true) :
    ∃ y∈X,R.lost (D.job a).1 (label (D.job a).1) (nearAt Q) y a := by
  rw [lostBy,Bool.or_eq_true] at h
  rcases h with earlier|later
  · obtain ⟨u,w,n⟩ := List.any_eq_true.mp earlier
    obtain ⟨z,hz,q,hq,rfl⟩ := (R.mem_prior label ..).mp w
    obtain ⟨y,t,hit⟩ := List.any_eq_true.mp n
    refine ⟨y,t,.inr ⟨z,(R.primary_iff ..).mpr hz,q,hq,?_⟩⟩
    exact decide_eq_true (Q.inside _ _ (in_bulk_ball.mp (of_decide_eq_true hit)))
  · obtain ⟨u,w,n⟩ := List.any_eq_true.mp later
    rw [following,contact,R.roster_here] at w
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp w
    obtain ⟨y,t,hit⟩ := List.any_eq_true.mp n
    exact ⟨y,t,.inl ⟨z,m,hit⟩⟩

abbrev Queries := (a : Fin D.jobs.length)→Fin (R.table label s e a).free→Trace v

theorem split_queries {w N : Nat} {L : Fin g→Nat}
    (B : D.Costed w N L) (i : Fin g) (X : R.Queries label s e)
    (f : R.Values label s e) :
    R.erased label s e i (fun a x => R.lostBy label Q a (X a x)) f=
      R.entry label s e i .primary [.direct] (fun a x => beforeHit home r (X a x)) f+
      R.entry label s e i .secondary [] (fun a x => afterHit Q (X a x))
        (R.skip label s e (fun a x => beforeHit home r (X a x)) f) :=
  R.both_entry label s e B i _ _ f

end BHPT.AtomPrep.AtomDecomposition.Expansion
