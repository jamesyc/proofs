module
public import BHPT.AtomDecompAUimage

@[expose] public section

/-! A common trial book for the S ordinary and terminal roles.
No terminal row is synthesized from measured counts. The choice
of laws, roster ownership and orientations precede all tape draws. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble TerminalMoments PinMerge PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v}

structure TipBook (R : D.Expansion) (A : U.Scaffold v) (n : Nat) where
  route : D.Routing A
  sound : D.Sound
  same : D.Recrop U
  size : ∀ i,(F i).order≤n+1
  order : v=2*n+1
  v0 : 0<v
  n0 : 0<n
  a : Nat
  b : Rat
  κ : Rat
  M : Rat
  b0 : 0<b
  b1 : b≤1
  k0 : 0<κ
  m1 : 1≤M
  gap : κ+5*PinFill.base v a M≤b
  book : RosterJointBook A.hub n a b M (rosterLoadProfile A.hub n v0)
  regular : book.RegularSources
  skip : ∀ i∈book.badGuests,(D i).terminal=[]

namespace TipBook
variable (J : TipBook R A n)

theorem margin : J.κ≤J.b := RosterJointBook.k_le J.v0 J.m1 J.gap

noncomputable def law := J.book.cutLaw J.v0 J.b0 J.b1 J.m1

noncomputable def seat : SeatPlan R v where
  p := EdgeLaw.Envelope.rate v J.κ J.M
  law a := J.law (R.pinType A a)
  trials a := J.book.trials J.v0 J.b0 J.b1 J.m1 J.k0 J.gap (R.pinType A a)

theorem bounded (a) : (J.seat.law a).Envelope J.κ J.M :=
  J.book.envelope J.v0 J.b0 J.b1 J.m1 J.k0 J.gap _

noncomputable def source (u) := sourceAt R A (J.route.owner u)
noncomputable def turn (u) := turnAt R A J.seat (J.route.owner u)
noncomputable def tipLaw (u : D.LeafID) := (J.law (J.source u)).orient (J.turn u)
noncomputable def plan := D.scheduledTips J.tipLaw

theorem openSource (u : D.LeafID) : ∀ y,J.book.allowed (J.source u) y=true :=
  J.route.unclipped R J.book J.skip J.regular u

theorem valid : J.plan.Valid J.b J.M :=
  J.plan.from_book J.book J.v0 J.b0 J.b1 J.m1 J.source J.turn
    J.openSource (fun _ => rfl)

theorem tight (i : Fin g) (y : Fin v) :
    J.plan.target i y≤SSeat.unit v J.κ*((D i).terminal.length:Rat) :=
  D.tips_bound J.sound J.tipLaw (fun u =>
    (J.book.envelope J.v0 J.b0 J.b1 J.m1 J.k0 J.gap (J.source u)).turn _) i y

noncomputable def measure : D.Payer A→Fin v→Rat
  | .inl p => J.book.pin.O p.1.val.site
  | .inr t => (J.seat.profile t.1 ((R.origin t.1).up t.2)).first

theorem stem_profile (u : D.LeafID) :
    (J.plan.law u).first=J.measure (J.route.owner u) := by
  have h := J.openSource u
  change ((J.law (sourceAt R A (J.route.owner u))).orient
      (turnAt R A J.seat (J.route.owner u))).first=_
  unfold source at h
  rcases e : J.route.owner u with ⟨p,j⟩|⟨a,x⟩
  · rw [e] at h
    exact J.book.regular_pin_matches J.v0 J.b0 J.b1 J.m1 p.val.site h
  · rfl

theorem ordinary_profile {u : D.LeafID} {a t}
    (site : J.route.owner u=.inr ⟨a,t⟩) :
    J.plan.law u=J.seat.profile a ((R.origin a).up t) := by
  change (J.law (sourceAt R A (J.route.owner u))).orient
      (turnAt R A J.seat (J.route.owner u))=_
  rw [site]
  rfl

theorem pinned_profile {u : D.LeafID} {h j}
    (site : J.route.owner u=.inl ⟨h,j⟩) :
    (J.plan.law u).first=J.book.pin.O h.val.site := by
  rw [J.stem_profile,site];rfl

end TipBook
end BHPT.AtomPrep.AtomDecomposition
