module
public import BHPT.PathCaseACanonicalKeyRecovery
public import BHPT.TerminalAnchorSeparation
public import BHPT.AtomDecompPsources

@[expose] public section

/-! Cropping can remove old attachments, never add them. This inherits
actual settled anchor separation from the *uncropped* run, without asking
for the false full-tree coverage of the recropped decomposition. -/
namespace BHPT.AtomPrep.AtomDecomposition.Recrop
open Coins Nibble PinMerge Decomp
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (C : D.Recrop U) {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (Z : FamilyAnchorState U v O E) (good : U.Sound) (done : Z.done)
    (far : Z.GuestFar) (link : Z.LinkFar) {r : Nat} (rad : r≤Z.S.radius)
    (R : D.Expansion) (a : Fin D.jobs.length)

include C good done far link rad in
theorem settled_crop_base :
    let T := R.table Z.label (fun _ _=>true) (fun _=>true) a
    (∀ k j,T.anchor k=T.anchor j→k=j) ∧ spread (rosterHome Z.S.fixedHubs) r (bulkBase T) := by
  intro T
  let i := (D.job a).1
  let A := (D.job a).2
  obtain ⟨B,old,_,sub⟩ := C.refine i A (D.job_mem a)
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp (U.jobs_mem.mpr old)
  let Q := (U.expand good).table Z.label (fun _ _=>true) (fun _=>true) b
  have e : U.job b=⟨i,B⟩ := hb
  have names (k : Fin T.fixed) : ∃ j : Fin Q.fixed,Q.anchor j=T.anchor k := by
    obtain ⟨j,h⟩ := List.mem_iff_get.mp (sub (A.fixed.get_mem k))
    have found (u : (i : Fin g) × OriginalAtom (F i) K)
        (eq : U.job b=u) (j : Fin u.2.fixed.length) :
        ∃ q : Fin Q.fixed,Q.anchor q=Z.label u.1 (u.2.fixed.get j) := by
      subst u
      exact ⟨j,rfl⟩
    obtain ⟨q,eq⟩ := found ⟨i,B⟩ e j
    rw [h] at eq
    exact ⟨q,eq⟩
  have guest : Q.guest=T.guest := by
    change (U.job b).1=i
    have pair : (U.job b).1=(⟨i,B⟩ : (i : Fin g) × OriginalAtom (F i) K).1 :=
      congrArg (fun u : (i : Fin g) × OriginalAtom (F i) K=>u.1) e
    exact pair
  have oldok := Z.settled_job_base good done far link rad (U.expand good) b (fun _ _=>true) (fun _=>true)
  refine ⟨?_,?_⟩
  · intro k j hk
    have live (x : Fin T.fixed) : A.fixed.get x∈(U i).placedIDs (Z.A i).1 :=
      (Z.full_placed done i).symm ▸ (good i).boundaryRole B old _ (sub (A.fixed.get_mem x))
    exact Decomp.get_inj A.fixedDistinct ((Z.A i).2.injection _ (live k) _ (live j) hk)
  · have ss : bulkBase T⊆bulkBase Q := by
      intro x m
      change x∈Sum.inr T.guest :: ((List.finRange T.fixed).map T.anchor).map Sum.inl at m
      change x∈Sum.inr Q.guest :: ((List.finRange Q.fixed).map Q.anchor).map Sum.inl
      rcases List.mem_cons.mp m with h|h
      · exact List.mem_cons.mpr (Or.inl (h.trans (congrArg Sum.inr guest).symm))
      obtain ⟨y,yn,hy⟩ := List.mem_map.mp h
      obtain ⟨k,_,hk⟩ := List.mem_map.mp yn
      obtain ⟨j,hj⟩ := names k
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨Q.anchor j,
        List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,
        (congrArg Sum.inl (hj.trans hk)).trans hy⟩))
    intro x hx y hy ne
    exact oldok.2 x (ss hx) y (ss hy) ne

end BHPT.AtomPrep.AtomDecomposition.Recrop
