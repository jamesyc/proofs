module
public import BHPT.PathChestArcBands

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z : Rat}

def paired (L : SideLayout b) (M : Fin j → List (Fin (hostOrder b)))
    (v : Triangle b) (s : Fin j) :=
  vacant L M false s v.x && vacant L M true s v.y

def slots (δ : Role → Rat) := δ .x*δ .y

/-- These are tests over *original J0 rows*. They do not involve
the graph or a changed mask in a J1 row. -/
structure Census (L : SideLayout b) (S : List (Fin j × Fin b))
    (M : Fin j → List (Fin (hostOrder b))) (δ : Role → Rat) (z : Rat) : Prop where
  duties : ∀ x, Near (FStock.guestCount fun s => task S s x) (δ .z*j) z
  triple : ∀ v : Triangle b,
    Near (FStock.guestCount fun s => task S s v.z && paired L M v s)
      (slots δ*δ .z*j) z
  four : ∀ (v : Triangle b) x, x ≠ v.x → x ≠ v.y → x ≠ v.z →
    Near (FStock.guestCount fun s => task S s x && (task S s v.z && paired L M v s))
      (slots δ*δ .z*δ .z*j) z
  two : ∀ v : Triangle b, Near (FStock.guestCount (paired L M v)) (slots δ*j) z
  disjoint : ∀ v w : Triangle b,
    w.x ≠ v.x → w.x ≠ v.y → w.y ≠ v.x → w.y ≠ v.y →
    Near (FStock.guestCount fun s => paired L M v s && paired L M w s)
      (slots δ*slots δ*j) z

theorem unchanged (q : J.FReceipt G L S M) :
    Census L S M δ z ↔ Census L q.terminal.pending q.terminal.forbidden δ z := by
  rw [q.pending,q.kept]

theorem guest_floor (h : Bounds t P Q b j r H) :
    (b:Rat) ≤ t*(j:Rat) := by
  rw [←Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h.guest_floor

theorem t_ge_one (h : Bounds t P Q b j r H) :
    (1:Rat) ≤ (t:Rat)*1 := by
  rw [Rat.mul_one]
  simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr
    (show 1 ≤ t from h.tpos)

end BHPT.PathCase.StageG
