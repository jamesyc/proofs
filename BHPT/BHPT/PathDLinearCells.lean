module
public import BHPT.PathDLinearReads

@[expose] public section

/-! Sufficient preselection census. Every row of the contract is an
ordinary count, measured before any selected-pair or D arm randomness.
The z coordinate in these counts means both sites originally free. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

open DLaw

def baseSize (b : Nat) (d : Rat) (n : Nat) := d^n*(b:Rat)

structure Measured (F d ξ g : Rat) : Prop where
  active : ∀ i a s,D.old i a s ≠ L.special
  physical : ∀ c A, Admissible c A →
    Near (((List.finRange b).countP (lane L G c A)):Rat) (baseSize b d A.length) ξ
  row : ∀ i c A, Admissible c A → A.length≤7 → ∀ r,
    Near (rowHits D i (lane L G c A) r) (incoming F r*baseSize b d A.length) ξ
  words : ∀ W, SignedWord W →
    Near (FStock.guestCount (fun i => W.all (fun x => both D i x.2 x.1)):Rat)
      (guestProduct j (incoming F) W) ξ
  old : ∀ x s y, G.Adj x (FStock.named L s y) → ∀ r,
    Near (crossHits D x y r) (incoming F r*g) ξ
  pool : ∀ i s (A : List V), A.Nodup → A.length≤2 → (∀ x∈A,x≠L.special) → ∀ r,
    Near (rowHits D i (sites L G s A) r) (incoming F r*baseSize b d A.length) ξ
  nearby : ∀ i x, x≠L.special → D.before i x=true → ∀ s,
    Near (rowHits D i (nearSite L G s x) .z) (incoming F .z*baseSize b d 1) ξ
  adjacent : ∀ i x, x≠L.special → D.before i x=true →
    Near (oldNeighbors D i x) (2*(q:Rat)*d) ξ

def effective (F p : Rat) := thin p (incoming F)

theorem aimed_mass (j : Nat) (d : Rat) (δ : Role→Rat) (c : Role) (A : List (Site b)) :
    predict (StageG.rate (j:=j) (fun _ => d) d δ) (A.map (aimed c)) = baseSize b d A.length := by
  induction A with
  | nil => simp [predict,baseSize]
  | cons a A ih =>
    have h : StageG.rate (j:=j) (fun _ => d) d δ (aimed c a) = d := by
      rcases a with ⟨r,x⟩
      cases c <;> cases r <;> rfl
    rw [List.map_cons,predict,h,ih,List.length_cons]
    unfold baseSize
    rw [Rat.pow_succ]
    grind only

theorem line_mass (d : Rat) (δ : Role→Rat) (i : Fin j) (c : Role) (A : List (Site b)) :
    predict (StageG.rate (fun _ => d) d δ) (mixedWord i c A) =
      δ c * baseSize b d A.length := by
  rw [mixedWord,predict,aimed_mass]
  cases c <;> rfl

structure Agreement (F p : Rat) (δ : Role→Rat) (α : Rat) : Prop where
  ε0 : 0≤α
  prices : ∀ c, (0≤effective F p c ∧ effective F p c≤1) ∧
    (0≤δ c ∧ δ c≤1) ∧ Near (effective F p c) (δ c) α

theorem guest_close {F p α : Rat} {δ : Role→Rat}
    (fit : Agreement F p δ α) (j : Nat) (W : List (Site b)) (size : W.length≤4) :
    Near (guestProduct j (effective F p) W) (guestProduct j δ W) ((j:Rat)*(4*α)) := by
  have m := panel_product W (f:=fun x => effective F p x.1) (g:=fun x => δ x.1)
    fit.ε0 (fun x _ => fit.prices x.1)
  have size' : (W.length:Rat)≤4 := Rat.natCast_le_natCast.mpr size
  have g := (m.grow (Rat.mul_le_mul_of_nonneg_right size' fit.ε0)).scale
    (Rat.natCast_nonneg (a:=j))
  unfold guestProduct
  rw [Rat.mul_comm _ (j:Rat),Rat.mul_comm _ (j:Rat)]
  exact g

end BHPT.PathCase.StageG.Arm
