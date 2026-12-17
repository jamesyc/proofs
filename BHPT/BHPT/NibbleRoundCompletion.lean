module
public import BHPT.NibbleAssembly
public import BHPT.NibbleInvariant

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem activeOn_initial (G : Hypergraph v m) (U : List (Fin v)) :
    activeOn (initial G) U=U.length := by
  simp [activeOn,count,initial]

/-!
The chosen rounds may depend on the entire previous state. After paying
all pathwise conditional costs, the output is one actual matching and
one additive error for *all* initial test expectations.
-/
theorem matching_from_controlled_rounds {ι : Type} (G : Hypergraph v m) (J B D : Nat)
    (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (C s a b : Rat) (c1 : 1≤C) (s0 : 0≤s) (s1 : s≤1) (a0 : 0≤a)
    (shape : ∀ j∈L,∀ t∈T j,t.length≤B)
    (boxed : ∀ j∈L,∀ t∈T j,∀ f∈t,f.Boxed C)
    (cover : ∀ j∈L,∀ t∈T j,∀ f∈t,f.site∈U j)
    (degree : ∀ j∈L,∀ x∈U j,count (T j) (fun t => hasSite t x)≤D)
    (Inv : Nat→State G→Prop) (start : Inv 0 (initial G))
    (next : ∀ i<J,∀ S,Inv i S → ∃ R : Round v m,Inv (i+1) (step S R.1 R.2) ∧
      ∀ j∈L, (activeOn (step S R.1 R.2) (U j):Rat) ≤ s*(activeOn S (U j):Rat)+a ∧
        Box (referenceTest (freezeTest (step S R.1 R.2) (T j))-referenceTest (freezeTest S (T j))) b) :
    ∃ S : State G, S.matching.Nodup ∧ ∀ j∈L,
      Box (actualTest S (T j)-referenceTest (T j))
        ((J:Rat)*b+2*C^B*(D:Rat)*(s^J*(U j).length+(J:Rat)*a)) := by
  obtain ⟨R,_,_,paid⟩ := controlled_run G (initial G) J L Inv
    (fun j S => (activeOn S (U j):Rat)) (fun j S => referenceTest (freezeTest S (T j)))
    s a b s0 s1 a0 start next
  let S := run (initial G) R
  refine ⟨S,matching_unique S,?_⟩
  intro j hj
  obtain ⟨live,cost⟩ := paid j hj
  rw [activeOn_initial G (U j)] at live
  rw [initial_test_reference G (T j)] at cost
  have hm := terminal_test_error S (T j) (U j) B D C c1 (shape j hj) (boxed j hj)
    (cover j hj) (degree j hj)
  let W := 2*C^B*(D:Rat)
  have wp : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))) Rat.natCast_nonneg
  have cap := Rat.mul_le_mul_of_nonneg_left live wp
  have h := (hm.weaken cap).add cost
  have e :
      (actualTest S (T j)-referenceTest (freezeTest S (T j)))+
        (referenceTest (freezeTest S (T j))-referenceTest (T j)) =
      actualTest S (T j)-referenceTest (T j) := by grind
  rw [e] at h
  change Box _ ((J:Rat)*b+W*(s^J*((U j).length:Rat)+(J:Rat)*a))
  rwa [Rat.add_comm] at h

theorem initialise_actual_product (S : State G) (a : Fin m→Rat) (T : List (Factor v m)) :
    actualProduct S (T.map (initialiseFactor G a))=actualProduct S T := by
  unfold actualProduct
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro f _
  rfl

theorem initialise_actual_test (S : State G) (a : Fin m→Rat) (T : ProductTest v m) :
    actualTest S (T.map fun t => t.map (initialiseFactor G a))=actualTest S T := by
  unfold actualTest
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact initialise_actual_product S a t

end BHPT.Nibble
