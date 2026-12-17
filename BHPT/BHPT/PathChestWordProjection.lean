module
public import BHPT.PathChestSmallScans

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z : Rat}

theorem aimed_price_step (c : Role) (x : Site b) :
    targetPrice p δ (aimed (j:=j) c x) =
      match (aimed (j:=j) c x).inspect with
      | some _ => 2*p
      | none => p := by
  rcases x with ⟨d,x⟩
  cases c <;> cases d <;> rfl

theorem projected_price (c : Role) (B : List (Site b)) :
    predict (targetPrice p δ) (B.map (aimed (j:=j) c)) =
      (((2^((B.map (aimed (j:=j) c)).filterMap Literal.inspect).length:Nat):Rat)*
        (p^B.length*(b:Rat))) := by
  induction B with
  | nil => simp [predict,Rat.pow_zero]
  | cons x B ih =>
    simp only [List.map_cons,List.filterMap_cons,List.length_cons,predict,
      ih,aimed_price_step,Rat.pow_succ]
    cases h : (aimed (j:=j) c x).inspect <;>
      simp only [List.length_cons,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat] <;>
      grind only

theorem mixed_price (g : Fin j) (c : Role) (B : List (Site b)) :
    predict (targetPrice p δ) (mixedWord g c B) =
      (((2^((mixedWord g c B).filterMap Literal.inspect).length:Nat):Rat)*
        (p^B.length*(δ c*(b:Rat)))) := by
  have v : targetPrice p δ (guestWord (b:=b) g c) = δ c := by cases c <;> rfl
  simp only [mixedWord,predict,v,projected_price,List.filterMap_cons,guest_plain]
  grind only

theorem Measured.links (h : Measured F p δ z) (under : z ≤ ((2*t:Nat):Rat)⁻¹*b) :
    RawLinks F.chest p t ∧ MixedLinks F.chest p δ t := by
  constructor
  · apply F.rawLinks_full
    intro c B e
    have m := h (B.map (aimed c)) ⟨c,B,e,.inl rfl⟩
    rw [projected_price] at m
    exact m.grow under
  apply F.mixedLinks_full
  intro w c B e len
  have m := h (mixedWord w c B) ⟨c,B,e,.inr ⟨w,len,rfl⟩⟩
  rw [mixed_price] at m
  exact m.grow under

end BHPT.PathCase.StageG
