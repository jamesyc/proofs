module
public import BHPT.AtomDecompAJplan

@[expose] public section

/-! Realize the catalogue using all legal prescription words
and all associated parent-word prices. The two variants include
the root tag exactly when the role uses its boundary edge. -/
namespace BHPT.AtomPrep.PinMerge.PinLibrary
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c} (S : PinLibrary P) (K : Nat)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

noncomputable def row (h : {h // h∈H}) (y : Fin v)
    (first : Bool) (X : BulkPattern v) (b : S.gate h.val y X) (f : S.Price K X) :=
  (S.probe K h.val y first X b f).column (A.active h.val h.property)

open scoped Classical in
noncomputable def offer (h : {h // h∈H}) (y : Fin v)
    (first : Bool) (X : BulkPattern v) : List (BulkColumn v g c) :=
  if b : S.gate h.val y X then
    (BulkWriter.table S.writers K S.amp X).attach.map (S.row K A h y first X b) else []

noncomputable def columns : List (BulkColumn v g c) :=
  H.attach.flatMap fun h => (List.range (K+1)).flatMap fun n =>
    (List.finRange v).flatMap fun y => [false,true].flatMap fun first =>
      (bulkPatterns v n).flatMap (S.offer K A h y first)

theorem member (h : {h // h∈H}) (y : Fin v) (first : Bool) (X : BulkPattern v)
    (b : S.gate h.val y X) (rank : X.length≤K) (f : S.Price K X) :
    S.row K A h y first X b f∈S.columns K A := by
  have t : first∈[false,true] := by cases first <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨h,List.mem_attach _ _,List.mem_flatMap.mpr
    ⟨X.length,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,List.mem_flatMap.mpr ⟨first,t,List.mem_flatMap.mpr
        ⟨X,bulk_patterns_complete X,?_⟩⟩⟩⟩⟩
  rw [offer,dite_eq_left b]
  exact List.mem_map.mpr ⟨f,List.mem_attach _ _,rfl⟩

theorem every {q : BulkColumn v g c} (m : q∈S.columns K A) :
    ∃ h : {h // h∈H},∃ y first X,∃ b : S.gate h.val y X,
      ∃ f : S.Price K X,q=S.row K A h y first X b f := by
  obtain ⟨h,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨n,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨first,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨X,_,m⟩ := List.mem_flatMap.mp m
  unfold offer at m
  split at m
  next good =>
    obtain ⟨f,_,e⟩ := List.mem_map.mp m
    exact ⟨h,y,first,X,good,f,e.symm⟩
  next => contradiction

end BHPT.AtomPrep.PinMerge.PinLibrary
