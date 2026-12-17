module
public import BHPT.AtomDecompAEplan

@[expose] public section

/-! Include both possible physical interface bits; the full
prescription word fixes the role's veto and its ideal price. -/
namespace BHPT.AtomPrep.PinMerge.PinSurvey
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {P : BulkPaint v g c} {R : D.Expansion} (S : PinSurvey R P)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

noncomputable def row (h : {h // h∈H}) (a : Jobs D)
    (y : Fin v) (first : Bool) (X : BulkPattern v) (b : S.gate h.val a y X) :=
  (S.probe h.val a y first X b).column (A.active h.val h.property)

open scoped Classical in
noncomputable def offer (h : {h // h∈H}) (a : Jobs D)
    (y : Fin v) (first : Bool) (X : BulkPattern v) : List (BulkColumn v g c) :=
  if b : S.gate h.val a y X then [S.row A h a y first X b] else []

noncomputable def columns : List (BulkColumn v g c) :=
  H.attach.flatMap fun h => (List.finRange D.jobs.length).flatMap fun a =>
    (List.finRange v).flatMap fun y => [false,true].flatMap fun first =>
      (bulkPatterns v (blank R y a).free).flatMap (S.offer A h a y first)

theorem member (h : {h // h∈H}) (a : Jobs D) (y : Fin v)
    (first : Bool) (X : BulkPattern v) (b : S.gate h.val a y X) :
    S.row A h a y first X b∈S.columns A := by
  have ok : X∈bulkPatterns v (blank R y a).free := by
    rw [←b.1]; exact bulk_patterns_complete X
  have f : first∈[false,true] := by cases first <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨h,List.mem_attach _ _,List.mem_flatMap.mpr
    ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,List.mem_flatMap.mpr ⟨first,f,List.mem_flatMap.mpr
        ⟨X,ok,?_⟩⟩⟩⟩⟩
  rw [offer,dite_eq_left b]
  exact List.mem_singleton_self _

theorem every {q : BulkColumn v g c} (m : q∈S.columns A) :
    ∃ h : {h // h∈H},∃ a y first X,∃ b : S.gate h.val a y X,q=S.row A h a y first X b := by
  obtain ⟨h,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨first,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨X,_,m⟩ := List.mem_flatMap.mp m
  unfold offer at m
  split at m
  next good => exact ⟨h,a,y,first,X,good,List.mem_singleton.mp m⟩
  next => contradiction

end BHPT.AtomPrep.PinMerge.PinSurvey
