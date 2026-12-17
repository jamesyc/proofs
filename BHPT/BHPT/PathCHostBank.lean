module
public import BHPT.PathCPanelMeasured

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

/-- The color may be assigned after the draw, but must agree with
that very draw; no second orientation or sampling is used here. -/
structure Color (L : SideLayout b) (color : V→Bool) : Prop where
  left : ∀ i,color (L.left.toFun i) = false
  right : ∀ i,color (L.right.toFun i) = true

noncomputable def onSide (G : Graph (hostOrder b)) (f color : V→Bool) (s : Bool)
    (X : List V) :=
  (PathMenu.eligible G (k:=0) (fun _ x => f x && color x == s) 0 X).length

theorem on_side {L : SideLayout b} {color : V→Bool}
    (c : Color L color) (G : Graph (hostOrder b)) (f : V→Bool) (off : f L.special = false)
    (s : Bool) (X : List V) :
    onSide G f color s X =
      (List.finRange b).countP (fun i => poolLabel G f X (FStock.named L s i)) := by
  unfold onSide PathMenu.eligible
  rw [←List.countP_eq_length_filter,Arm.split_active L _ (by simp [off])]
  cases s <;> simp [poolLabel,FStock.named,FStock.embed,c.left,c.right]

theorem site_price {A : List V} {L : SideLayout b} {H G : Graph (hostOrder b)}
    {S : List (V→Bool)} {d ξ z u : Rat} {r s : Nat}
    (P : Panel A L H G S d ξ z r)
    {color f : V→Bool} (c : Color L color)
    (plain : Supported A L.special H S d ξ s full 1)
    (slot : Supported A L.special H S d ξ s f u) (off : f L.special=false)
    (k : Bool) (X : List V) (nd : X.Nodup) (len : X.length≤8)
    (active : ∀ x∈X,x≠L.special) :
    Near (onSide G f color k X:Rat) (u*(b:Rat)*d^X.length) (radius r s ξ z) := by
  rw [on_side c G f off]
  have price : u*Arm.baseSize b d X.length = u*(b:Rat)*d^X.length := by
    unfold Arm.baseSize
    grind only
  rw [←price]
  have h : poolLabel G full [] = full := by funext x; simp [poolLabel]
  cases k
  · have e := rectangle P slot plain nd (X:=X) (Y:=[]) (by simp)
      len active (by simp)
    have pair : hit L (poolLabel G f X) full =
        fun i => poolLabel G f X (FStock.named L false i) := by
      funext i; simp [hit,FStock.named,FStock.embed]
    simpa only [counted,h,pair,Rat.mul_one,List.length_nil,Nat.add_zero] using e
  · have e := rectangle P plain slot (X:=[]) (Y:=X) (by simp) nd
      (by simpa using len) (by simp) active
    have pair : hit L full (poolLabel G f X) =
        fun i => poolLabel G f X (FStock.named L true i) := by
      funext i; simp [hit,FStock.named,FStock.embed]
    simpa only [counted,h,pair,Rat.one_mul,List.length_nil,Nat.zero_add] using e

end BHPT.PathCase.StageG.CPanel
