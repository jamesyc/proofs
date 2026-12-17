module
public import BHPT.PathCPanelEdits

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

/-- A half-panel before matched-edge payment. Its score uses only individual
host labels and the older guest masks, never the eventual matching. -/
structure Marginal (A : List V) (o : V) (H : Graph (hostOrder b))
    (d ξ : Rat) (f : V→Bool) (u : Rat) : Prop where
  unit : 0≤u ∧ u≤1
  count : ∀ X : List V, X.Nodup → X.length≤8 → (∀ x∈X, x≠o) →
    Near (A.countP (poolLabel H f X):Rat) (u*d^X.length*(A.length:Rat)) ξ

/-- Match the surviving actual mask to one frozen at draw time,
charging changes explicitly, including all sites spent in that guest. -/
def Supported (A : List V) (o : V) (H : Graph (hostOrder b))
    (S : List (V→Bool)) (d ξ : Rat) (s : Nat) (g : V→Bool) (u : Rat) :=
  ∃ f∈S, Marginal A o H d ξ f u ∧ edits (List.finRange (hostOrder b)) f g ≤ s

theorem fixed {A : List V} {o : V} {H : Graph (hostOrder b)} {S : List (V→Bool)}
    {d ξ u : Rat} {s : Nat} {f : V→Bool} (mem : f∈S) (h : Marginal A o H d ξ f u) :
    Supported A o H S d ξ s f u := ⟨f,mem,h,by simp [edits]⟩

def radius (r s : Nat) (ξ z : Rat) : Rat :=
  ((s+s+8*r:Nat):Rat) + (z + (ξ+ξ+1))

theorem unit_mul {u v : Rat} (a : 0≤u ∧ u≤1) (c : 0≤v ∧ v≤1) :
    0≤u*v ∧ u*v≤1 := by
  have e := Rat.mul_le_mul_of_nonneg_right a.2 c.1
  rw [Rat.one_mul] at e
  exact ⟨Rat.mul_nonneg a.1 c.1,Rat.le_trans e c.2⟩

theorem unit_pow {d : Rat} (h : 0≤d ∧ d≤1) (n : Nat) : 0≤d^n ∧ d^n≤1 := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact unit_mul ih h

theorem product (d : Rat) (m n : Nat) : d^(m+n) = d^m*d^n := by
  induction n with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

structure Panel (A : List V) (L : SideLayout b) (H G : Graph (hostOrder b))
    (S : List (V→Bool)) (d ξ z : Rat) (r : Nat) : Prop where
  size : A.length = 2*b
  bn : 1 ≤ b
  width : 0 ≤ ξ
  unit : 0≤d ∧ d≤1
  sample : Drawn A L H S z
  paid : Damage L.special H G r

/-- X and Y need only be internally simple. They may overlap, and may
depend on the entire realised draw. Only their combined length is paid. -/
theorem rectangle {A : List V} {L : SideLayout b} {H G : Graph (hostOrder b)}
    {S : List (V→Bool)} {d ξ z u v : Rat} {r s : Nat}
    (C : Panel A L H G S d ξ z r) {f g : V→Bool}
    (P : Supported A L.special H S d ξ s f u)
    (Q : Supported A L.special H S d ξ s g v)
    {X Y : List V} (nx : X.Nodup) (ny : Y.Nodup) (size : X.length+Y.length≤8)
    (ax : ∀ x∈X, x≠L.special) (ay : ∀ y∈Y, y≠L.special) :
    Near (counted L (poolLabel G f X) (poolLabel G g Y))
      (u*v*Arm.baseSize b d (X.length+Y.length)) (radius r s ξ z) := by
  obtain ⟨p,pm,pa,pd⟩ := P
  obtain ⟨q,qm,qa,qd⟩ := Q
  have smallX : X.length≤8 := by omega
  have smallY : Y.length≤8 := by omega
  have raw := C.sample _ (entry pm smallX) _ (entry qm smallY)
  have μ := centered C.size C.bn (unit_mul pa.unit (unit_pow C.unit X.length))
    (unit_mul qa.unit (unit_pow C.unit Y.length)) C.width
    (pa.count X nx smallX ax) (qa.count Y ny smallY ay)
  have price : u*d^X.length*(v*d^Y.length)*(b:Rat) =
      u*v*Arm.baseSize b d (X.length+Y.length) := by
    unfold Arm.baseSize
    rw [product]
    grind only
  rw [price] at μ
  have x := projection C.paid pd ax L.left
  have y := projection C.paid qd ay L.right
  have e := both (List.finRange b) (poolLabel H p X ∘ L.left.toFun)
    (poolLabel G f X ∘ L.left.toFun) (poolLabel H q Y ∘ L.right.toFun)
    (poolLabel G g Y ∘ L.right.toFun)
  have fit : s+X.length*r+(s+Y.length*r) ≤ s+s+8*r := by
    have h := Nat.mul_le_mul_right r size
    rw [Nat.add_mul] at h
    omega
  have movement := cost _ _ _ (Nat.le_trans e (Nat.le_trans (Nat.add_le_add x y) fit))
  exact movement.combine (raw.combine μ)

end BHPT.PathCase.StageG.CPanel
