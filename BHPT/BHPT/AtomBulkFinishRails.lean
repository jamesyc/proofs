module
public import BHPT.AtomBulkFinishRowTerm
public import BHPT.AtomAnchorRunFromTape

@[expose] public section

/-! # From the universal finite menu to any reached row
`Rails` contains the same elementary height and load inequalities
as the paid native construction. In particular, it does not charge
all old slots at a hub as a thin static unavailable set. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(D i).newOrder.length}


open BulkSnapshot
variable {r d j k l pair cap b : Nat} {P : NativeAnchorPaint v g c}
    {s a η δ : Rat} {z : Fin v}
namespace BulkBoard

structure Rails (B : BulkBoard R v c) (r pair cap b d : Nat) (i : Fin g) where
  meeting : ∀ j,(D j).MeetingOlder
  radius : 2*r≤B.reach
  pair0 : 0<pair
  cap0 : 0<cap
  degree : Nat
  bounded : ∀ x,(rosterIncidence B.bank.roster x).length≤degree
  pairB : Nat
  hostB : Nat
  pairs : cap+b≤pairB*pair
  hosts : Series (fun i => 2*(D i).linkCount+(D i).newOrder.length)≤hostB*cap
  size : (D i).newOrder.length+((D i).skeleton.length+7)*(degree+1)^B.reach+
      2*pairB+2*(cap+b)+hostB≤d

theorem Rails.support (path : B.Rails r pair cap b d i) (good : D.Sound)
    (state : A.ShortReady B.bank.roster B.reach pair cap b)
    (h : (A.cur.A i).1<(D i).newOrder.length) :
    FixedQueryGood B.geometry r i ((A.cur.A i).2.directLabels h) ∧
    anchorReject (A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard h)
       ((A.cur.A i).2.earlierLabels h) ((A.cur.A i).2.directLabels h))≤d := by
  obtain ⟨priced,guests,hosts,rosterOK,radiusOK,pairOK,hostOK⟩ := state
  have f := A.cur.current_fixed_query good path.meeting guests hosts i h r (radiusOK.symm ▸ path.radius)
  rw [rosterOK] at f
  refine ⟨f,Nat.le_trans (A.cur.S.rejected i _ _ _) ?_⟩
  have guard := A.cur.full_guard_bound good i h path.degree path.pairB (cap+b) path.hostB
    (fun x => by rw [rosterOK]; exact path.bounded x) (by rw [pairOK]; exact path.pair0)
    (by rw [hostOK]; exact path.cap0)
    (fun x => Nat.le_trans (priced.raw_degrees good x).1 (by simpa only [pairOK,hostOK] using path.pairs))
    (fun x => by simpa only [hostOK] using (priced.raw_degrees good x).2)
    (Nat.le_trans (A.cur.total_anchor_charge_le good priced.stocks) (by rw [hostOK]; exact path.hosts))
  rw [radiusOK] at guard
  exact Nat.le_trans guard path.size

variable (B : BulkBoard R v c)

def AllRows (P : NativeAnchorPaint v g c) (r d : Nat) (i : Fin g) (p e : Rat) :=
  ∀ Y : Trace v,Y.length≤2→FixedQueryGood B.geometry r i Y→
    ∀ A : Fin v→Bool,anchorReject A≤d→
    (∀ y,0≤anchorMeasure (((aux P).tags B.status B.tape).raw i Y) A y ∧
      anchorMeasure (((aux P).tags B.status B.tape).raw i Y) A y≤p)→B.Quoted P r i Y A e

theorem all_rows {J : List (BulkWriter v B.p)} {H : BulkSnapshot B.paint P B.ink.ordinaryEdge s C a}
    (screen : H.Screens B.geometry r z J K B.amp δ B.status B.tape)
    (listed : ∀ t,(⟨(B.cell t).source,(B.cell t).trials⟩ : BulkWriter v B.p)∈J)
    (active : ∀ x y,y∉B.gate.banned (.inl x)→P.queryEdge x y=true)
    (slot : anchorReject (P.staticSlot i)≤j) (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (cap : ∀ x,(B.gate.banned (.inl x)).length≤l)
    (room : η*(v:Rat)+(d:Rat)*C^4≤(v:Rat)/2)
    (full : ∀ Y : Trace v,Y.length≤2→FixedQueryGood B.geometry r i Y→
      Box (anchorSum (((aux P).tags B.status B.tape).raw i Y)-(v:Rat)) (η*(v:Rat))) :
    B.AllRows P r d i p (frame v C (B.amp^3) η δ d (j+3*k) l p) := by
  intro Y two old A guard mass
  exact B.quote screen listed active slot edge cap two old
    ⟨full Y two old,Rat.le_trans (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr guard) (Rat.pow_nonneg H.rate.C0))) room⟩ guard mass

def Posted (P : NativeAnchorPaint v g c) (pair cap b : Nat) (M : NativeAnchorRun good p A W) :=
  M.Consistent (fun X => X.ShortReady B.bank.roster B.reach pair cap b)
    (fun X i h row => row.tags=(aux P).tags B.status B.tape ∧
      row.charge=anchorCharge D i ((D i).current (X.cur.A i).1 h))

end BulkBoard
end BHPT.AtomPrep.PinMerge
