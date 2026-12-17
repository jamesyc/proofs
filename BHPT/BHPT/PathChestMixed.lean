module
public import BHPT.PathChestAllFaces

@[expose] public section

/-! Guest-side probes used by the physical stage. Exactly one
additional address is inspected at the variable index. The earlier
raw language knows the physical edges without orientation, so every
incident side contributes the usual factor 2 on that side only. -/
namespace BHPT.PathCase.Engine
variable {b j t w : Nat} {C : Chest b j} {A : Direction b} {p : Rat} {δ : Role → Rat}

def guestWord (g : Fin j) : Role → Literal b j
  | .x => .mask g false
  | .y => .mask g true
  | .z => .task g

def mark (C : Chest b j) (g : Fin j) (c : Role) (x : Fin b) :=
  (guestWord (b:=b) g c).atIndex C x

def mixedWord (g : Fin j) (c : Role) (B : List (Site b)) :=
  guestWord g c :: B.map (aimed (j:=j) c)

theorem guest_plain (g : Fin j) (c : Role) :
    (guestWord (b:=b) g c).inspect = none := by cases c <;> rfl

theorem lawful_mixed (g : Fin j) (c : Role) (B : List (Site b))
    (h : Admissible c B) : Literal.Lawful (mixedWord g c B) := by
  unfold Literal.Lawful mixedWord
  rw [List.filterMap_cons,guest_plain];exact aimed_lawful c B h.2.1

def mixedProbe (C : Chest b j) (g : Fin j) (c : Role)
    (B : List (Site b)) (h : Admissible c B) :=
  Literal.test C (mixedWord g c B) (lawful_mixed g c B h)

def MixedLinks (C : Chest b j) (p : Rat) (δ : Role → Rat) (t : Nat) :=
  ∀ g c B (h : Admissible c B), B.length ≤ 7 →
    let T := mixedProbe C g c B h
    Near (T.raw C)
      (((2^T.poles.length:Nat):Rat) * (p^B.length * (δ c*b))) (((2*t:Nat):Rat)⁻¹*b)

def markedCount (E : ArcStock b) (C : Chest b j) (g : Fin j)
    (c : Role) (B : List (Site b)) :=
  (List.finRange b).countP (fun x => mark C g c x && canSee E c B x)

theorem read_mixed (q : C.Frame A) (g : Fin j)
    {c : Role} {B : List (Site b)} (h : Admissible c B) :
    (mixedProbe C g c B h).hits A = markedCount (full C A) C g c B := by
  unfold mixedProbe SideProbe.hits SideProbe.after Literal.test markedCount
  apply congrArg (fun f => (List.finRange b).countP f)
  funext z
  dsimp only
  rw [← fired_all,mixedWord,List.all_cons]
  have eq : fired C A z (guestWord g c) = mark C g c z := by
    simp [fired,guest_plain,mark]
  rw [eq]
  apply congrArg (mark C g c z && ·)
  apply Bool.eq_iff_iff.mpr
  simp only [canSee,List.all_map,Function.comp_def,List.all_eq_true]
  exact ⟨fun e v hv => (aimed_iff q (h.2.2 v hv) z).mp (e v hv),
    fun e v hv => (aimed_iff q (h.2.2 v hv) z).mpr (e v hv)⟩

def GuestOrder (E : ArcStock b) (C : Chest b j) (p : Rat) (δ : Role → Rat) (d : Rat) :=
  ∀ g c B, Admissible c B → B.length ≤ 7 →
    Near (markedCount E C g c B) (p^B.length * (δ c*b)) (d*b)

theorem mixed_density (q : C.Frame A) (base : MixedLinks C p δ t)
    (tp : 0 < t) (good : 2*t ≤ w)
    (hitsOk : ∀ (L : List (Literal b j)) (h : Literal.Lawful L),
      L.length ≤ 8 → (Literal.test C L h).released C A (b/w)) :
    GuestOrder (full C A) C p δ (t:Rat)⁻¹ := by
  intro g c B h few
  let T := mixedProbe C g c B h
  have size : (mixedWord g c B).length ≤ 8 := by
    rw [mixedWord,List.length_cons,List.length_map];omega
  have a : T.released C A (b/w) := hitsOk _ (lawful_mixed g c B h) size
  let d := 2^T.poles.length
  have d1 : 1 ≤ d := Nat.pow_pos (by decide)
  have d0 : 0 < (d:Rat) := Rat.natCast_pos.mpr d1
  have r := (window_rat a).symm
  rw [Rat.natCast_mul,Rat.natCast_mul] at r
  have u := r.combine (base g c B h few)
  have y : 1 ≤ (d:Rat) := Rat.natCast_le_natCast.mpr d1
  have e0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (by omega : 0 < 2*t)))) (Rat.natCast_nonneg (a:=b))
  have enlarge := Rat.mul_le_mul_of_nonneg_right y e0
  rw [Rat.one_mul] at enlarge
  have room := Rat.mul_le_mul_of_nonneg_left (half_room (b:=b) tp good) (Rat.le_of_lt d0)
  have z : (d:Rat) * ((b/w:Nat):Rat) + ((2*t:Nat):Rat)⁻¹*b ≤ d*((t:Rat)⁻¹*b) := by
    rw [Rat.mul_add] at room
    exact Rat.le_trans (Rat.add_le_add_left.mpr enlarge) room
  have v := u.grow z
  rw [←read_mixed q g h]
  exact ⟨Rat.le_of_mul_le_mul_left (by rw [Rat.mul_add];exact v.up) d0,
    Rat.le_of_mul_le_mul_left (by rw [Rat.mul_add];exact v.down) d0⟩

end BHPT.PathCase.Engine
