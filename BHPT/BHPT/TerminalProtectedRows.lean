module
public import BHPT.TerminalJRows

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

def coordinateProduct (A : List α) : RangedRead α :=
  ReadBit.weightedProduct (A.map ReadBit.coordinate) 1

theorem coordinate_product_eval (A : List α) (ω : α→Bool) :
    (coordinateProduct A).eval ω=indicator (A.all ω) := by
  simp only [coordinateProduct,ReadBit.weightedProduct,List.all_map,Function.comp_def,
    ReadBit.coordinate,indicator]

theorem coordinate_product_addresses (A : List α) :
    (coordinateProduct A).addresses=A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change [a]++(coordinateProduct A).addresses = a::A
    rw [ih]; rfl

theorem coordinate_product_width (A : List α) : (coordinateProduct A).width=1 := by
  change (if (0:Rat)≤1 then (1:Rat) else -1)=1
  decide

theorem coordinate_product_mean (L A : List α) (nd : L.Nodup) (aNd : A.Nodup) (sub : A⊆L)
    (p : Rat) :
    expectation (fun _ => p) L (coordinateProduct A).eval=p^A.length := by
  let W := A.map (fun a => (a,true))
  have ef : (coordinateProduct A).eval=(fun ω => indicator (takes W ω)) := by
    funext ω
    rw [coordinate_product_eval]
    simp only [takes,W,List.all_map,Function.comp_def,validBit,Bool.true_beq]
  have fst : W.map Prod.fst=A := by simp [W,List.map_map,Function.comp_def]
  rw [ef,joint_event (fun _ => p) L W nd (fst.symm ▸ aNd) (fst.symm ▸ sub)]
  simp only [W,List.map_map,Function.comp_def,prescribedWeight]
  clear fst ef W aNd sub nd L
  induction A with
  | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,Rat.pow_zero]
  | cons x A ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih,Rat.pow_succ]
    exact Rat.mul_comm _ _

end BHPT.Coins

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

/-- Equality of two physical addresses means equality of unordered
endpoint sets. The fixed and moving ends are not confused. -/
theorem physical_address_cases {a b c d : Fin v} {ne₁ : a≠b} {ne₂ : c≠d}
    (e : Edge.ofDistinct a b ne₁=Edge.ofDistinct c d ne₂) :
    (a=c ∧ b=d)∨(a=d ∧ b=c) := by
  unfold Edge.ofDistinct at e
  split at e <;> split at e
  all_goals
    have h := congrArg Subtype.val e
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    first | exact Or.inl ⟨l,r⟩ | exact Or.inl ⟨r,l⟩ | exact Or.inr ⟨l,r⟩ | exact Or.inr ⟨r,l⟩

abbrev CleanPathTip (y x : Fin v) := {z : Fin v // z≠y ∧ z≠x}
abbrev CleanMaskTip (y : Fin v) := {z : Fin v // z≠y}

def pathCoordinates (y x : Fin v) (z : CleanPathTip y x) : List (Address v g) :=
  [.inl (Edge.ofDistinct y z.val z.property.1.symm),
   .inl (Edge.ofDistinct x z.val z.property.2.symm)]

def maskCoordinates (y : Fin v) (i j : Fin g) (z : CleanMaskTip y) : List (Address v g) :=
  .inl (Edge.ofDistinct y z.val z.property.symm) :: .inr (i,z.val) ::
    (if i=j then [] else [.inr (j,z.val)])

theorem path_coords_nd (y x : Fin v) (xy : y≠x) (z : CleanPathTip y x) :
    (pathCoordinates (g := g) y x z).Nodup := by
  have ne : Edge.ofDistinct y z.val z.property.1.symm ≠ Edge.ofDistinct x z.val z.property.2.symm := by
    intro q
    rcases physical_address_cases q with h|h
    · exact xy h.1
    · exact z.property.1 h.1.symm
  simp [pathCoordinates,ne]

theorem mask_coords_nd (y : Fin v) (i j : Fin g) (z : CleanMaskTip y) :
    (maskCoordinates y i j z).Nodup := by
  by_cases h : i=j <;> simp [maskCoordinates,h]

theorem path_coords_separate (y x : Fin v) {z t : CleanPathTip y x} (zt : z≠t)
    {a : Address v g} (hz : a∈pathCoordinates y x z) (ht : a∈pathCoordinates y x t) : False := by
  have neq : z.val≠t.val := fun h => zt (Subtype.ext h)
  simp only [pathCoordinates,List.mem_cons,List.not_mem_nil,or_false] at hz ht
  rcases hz with h|h <;> rcases ht with k|k <;>
  have e := physical_address_cases (Sum.inl.inj (h.symm.trans k)) <;>
  rcases e with e|e
  all_goals first | exact neq e.2 | exact t.property.1 e.1.symm | exact t.property.2 e.1.symm

theorem mask_coords_separate (y : Fin v) (i j : Fin g) {z t : CleanMaskTip y} (zt : z≠t)
    {a : Address v g} (hz : a∈maskCoordinates y i j z) (ht : a∈maskCoordinates y i j t) : False := by
  have neq : z.val≠t.val := fun h => zt (Subtype.ext h)
  have shape (u : CleanMaskTip y) (h : a∈maskCoordinates y i j u) :
      a=.inl (Edge.ofDistinct y u.val u.property.symm) ∨ a=.inr (i,u.val) ∨ a=.inr (j,u.val) := by
    by_cases b : i=j
    · simp only [maskCoordinates,b,ite_true,List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.imp_right (fun p => Or.inl (b ▸ p))
    · simpa only [maskCoordinates,b,ite_false,List.mem_cons,List.not_mem_nil,or_false] using h
  rcases shape z hz with h|h|h <;> rcases shape t ht with k|k|k
  · rcases physical_address_cases (Sum.inl.inj (h.symm.trans k)) with p|p
    · exact neq p.2
    · exact t.property p.1.symm
  · cases h.symm.trans k
  · cases h.symm.trans k
  · cases h.symm.trans k
  · exact neq (congrArg Prod.snd (Sum.inr.inj (h.symm.trans k)))
  · exact neq (congrArg Prod.snd (Sum.inr.inj (h.symm.trans k)))
  · cases h.symm.trans k
  · exact neq (congrArg Prod.snd (Sum.inr.inj (h.symm.trans k)))
  · exact neq (congrArg Prod.snd (Sum.inr.inj (h.symm.trans k)))

def protectedPathTerms (y x : Fin v) (Z : List (CleanPathTip y x)) : List (RangedRead (Address v g)) :=
  Z.map (fun z => coordinateProduct (pathCoordinates y x z))

def protectedMaskTerms (y : Fin v) (i j : Fin g) (Z : List (CleanMaskTip y)) :
    List (RangedRead (Address v g)) :=
  Z.map (fun z => coordinateProduct (maskCoordinates y i j z))

theorem protected_path_mean (L : List (Address v g)) (nd : L.Nodup) (p : Rat)
    (y x : Fin v) (xy : y≠x) (Z : List (CleanPathTip y x))
    (all : ∀ z∈Z,pathCoordinates (g := g) y x z⊆L) :
    expectation (fun _ => p) L (scoreOf (protectedPathTerms y x Z))=(Z.length:Rat)*p^2 := by
  unfold scoreOf protectedPathTerms
  simp only [List.map_map,Function.comp_def]
  rw [expectation_sum]
  have eq (z : CleanPathTip y x) (hz : z∈Z) :
      expectation (fun _ => p) L (fun ω => (coordinateProduct (pathCoordinates y x z)).eval ω)=p^2 :=
    coordinate_product_mean L _ nd (path_coords_nd y x xy z) (all z hz) p
  rw [List.map_congr_left eq,rat_sum_const]

theorem protected_mask_mean (L : List (Address v g)) (nd : L.Nodup) (p : Rat)
    (y : Fin v) (i j : Fin g) (Z : List (CleanMaskTip y))
    (all : ∀ z∈Z,maskCoordinates y i j z⊆L) :
    expectation (fun _ => p) L (scoreOf (protectedMaskTerms y i j Z))=
      (Z.length:Rat)*p^(if i=j then 2 else 3) := by
  unfold scoreOf protectedMaskTerms
  simp only [List.map_map,Function.comp_def]
  rw [expectation_sum]
  have eq (z : CleanMaskTip y) (hz : z∈Z) :
      expectation (fun _ => p) L (fun ω => (coordinateProduct (maskCoordinates y i j z)).eval ω)=
        p^(if i=j then 2 else 3) := by
    rw [coordinate_product_mean L _ nd (mask_coords_nd y i j z) (all z hz) p]
    by_cases h : i=j <;> simp [maskCoordinates,h]
  rw [List.map_congr_left eq,rat_sum_const]

end BHPT.TerminalMoments
