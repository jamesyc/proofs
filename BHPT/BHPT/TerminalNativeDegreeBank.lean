module
public import BHPT.TerminalNativeDegreeRun
public import BHPT.AtomDecompAPstart

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v)

/-- The actual guest pin demand is already bounded by the original
tree size. A guest with a nonempty pin list also has its actual
skeleton hub, so the vertex bound pays one less pin. -/
theorem guest_pin_budget {n : Nat} (size : ∀ i,(F i).order≤n+1) (i : Fin g) :
    guestPinLoad X.hub i≤n := by
  rw [X.quota]
  let L := (U i).hubs.flatMap (U i).pins
  let S := (U i).skeleton
  have d : (S++L).Nodup := (X.valid i).old_nodup (U i)
  have h := d.length_le_of_subset (l₂:=List.finRange (F i).order) (fun _ _ => List.mem_finRange _)
  rw [List.length_append,List.length_finRange] at h
  by_cases nz : L=[]
  · change L.length≤n; rw [nz]; exact Nat.zero_le _
  · have ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nz
    have ⟨p,ph,_⟩ := List.mem_flatMap.mp hx
    have a : p∈S := (X.valid i).hubsInside ph
    have b := List.length_pos_of_mem a
    have k := size i
    change L.length≤n
    omega

/-- A certificate for the literal bank constructed from the
actual scaffold and this very roster book. -/
structure SourceDegreeBank {n E : Nat} {a M : Rat} {Q : LoadProfile v}
    (book : RosterJointBook X.hub n E a M Q) (C : SColorScale) where
  bank : NativeBank v g
  named : bank.named (rosterHome X.hub)
  lines : bank.lines=(rosterPins X.hub (X.actualPinPool book.pin.exceptional X.bound.radius)).map RosterPin.line
  scale : bank.scale=inflation (1-C.ρ) C.ζ
  mass : ∀ t∈rosterPins X.hub (X.actualPinPool book.pin.exceptional X.bound.radius),
    bank.mass t.line=rosterBase book.pin.O t.hub t.tip

theorem source_degree_bank_exists {n E : Nat} {a M : Rat} {Q : LoadProfile v}
    (book : RosterJointBook X.hub n E a M Q) (C : SColorScale)
    (order : v=2*n+1) (size : ∀ i,(F i).order≤n+1)
    (a0 : 0<a) (a1 : a≤1) (ρ : 8*C.ρ≤a/2) (ζ : 8*C.ζ≤a/2) :
    Nonempty (X.SourceDegreeBank book C) := by
  obtain ⟨B,named,_,lines,scale,mass⟩ := actual_bank_from_calibrated_roster X.hubRun n order
    (X.guest_pin_budget size) a C.ρ C.ζ a0 a1 C.ρ0 ρ C.ζ0 ζ
    X.skeletonEdges X.occupied X.bound.radius E book.pin
  exact ⟨⟨B,named,lines,scale,mass⟩⟩

namespace SourceDegreeBank
variable {X} {n E : Nat} {a M : Rat} {Q : LoadProfile v}
variable {book : RosterJointBook X.hub n E a M Q} {C : SColorScale}
variable (S : X.SourceDegreeBank book C)

/-- The profile and mask are fixed by construction, not
compatibility hypotheses of a caller-selected offer. -/
def offer (T : SColorTargets S.bank C) (d : Nat) (protect : C.ρ<1)
    (v0 : 0<v) (M0 : 0≤M) (low : ∀ h∈X.hub,0<h.pins) :
    BulkHubOffer (T.bulkPaint d S.scale protect) X.hub where
  mask := X.actualPinPool book.pin.exceptional X.bound.radius
  profile := book.pin.O
  upper := M
  upper0 := M0
  order := v0
  active := low
  unique := X.hub_key_nd
  named := S.named
  lines := S.lines
  mass := S.mass
  limit h _ y _ := (book.pin.absolute h.site y).2

@[simp] theorem offer_profile (T : SColorTargets S.bank C) (d : Nat) (protect : C.ρ<1)
    (v0 : 0<v) (M0 : 0≤M) (low : ∀ h∈X.hub,0<h.pins) :
    (S.offer T d protect v0 M0 low).profile=book.pin.O := rfl

@[simp] theorem offer_mask (T : SColorTargets S.bank C) (d : Nat) (protect : C.ρ<1)
    (v0 : 0<v) (M0 : 0≤M) (low : ∀ h∈X.hub,0<h.pins) :
    (S.offer T d protect v0 M0 low).mask=X.actualPinPool book.pin.exceptional X.bound.radius := rfl

@[simp] theorem offer_upper (T : SColorTargets S.bank C) (d : Nat) (protect : C.ρ<1)
    (v0 : 0<v) (M0 : 0≤M) (low : ∀ h∈X.hub,0<h.pins) :
    (S.offer T d protect v0 M0 low).upper=M := rfl


section WithSeats
variable {v0 : 0<v} {book : RosterJointBook X.hub n E a M (rosterLoadProfile X.hub n v0)}
variable (B : X.SourceDegreeBank book C)
variable {D : AtomDecomposition F K} {R : D.Expansion} {κ : Rat}

/-- Build the sampler's targets from the old roster bank and the
later original seat ledger, with no independent residual choice. -/
noncomputable def targets (order : v=2*n+1) (n0 : 0<n) (a0 : 0<a)
    (rem : C.δ≤a) (kb : κ≤a) (a1 : a≤1) (k0 : 0<κ)
    (fresh : D.Sound) (same : D.Recrop U) (size : ∀ i,(F i).order≤n+1)
    (pay : 2≤(κ-C.κ)*(v:Rat)) (S : SeatPlan R v) (limits : ∀ q,(S.law q).Envelope κ M)
    (T : Fin g→Fin v→Rat) (tight : ∀ i y,T i y≤SSeat.unit v κ*((D i).terminal.length:Rat))
    (t0 : ∀ i y,0≤T i y) : SColorTargets B.bank C :=
  X.from_seats order v0 n0 a0 book X.skeletonEdges X.occupied X.bound.radius
    B.bank B.lines B.mass C rem kb a1 k0 fresh same size pay S limits T tight t0

theorem book_ideal_symmetric (T : SColorTargets B.bank C) (source : T.remainder=book.residual)
    (x y : Fin v) : T.ideal x y=T.ideal y x := by
  unfold SColorTargets.ideal
  rw [source,book.exact_residual x y,book.exact_residual y x,Rat.add_comm]

private theorem reserve_positive (rem : C.δ≤a) (a1 : a≤1) : C.ρ<1 := by
  have b := C.vacancyPhysical
  have z := C.ζ0
  grind

private theorem active_from_low (L : Nat) (v0 : 0<v) (low : ∀ u∈X.hub,v≤L*u.pins) :
    ∀ u∈X.hub,0<u.pins := by
  intro u m
  apply Classical.byContradiction
  intro np
  have z : u.pins=0 := by omega
  have b := low u m
  rw [z,Nat.mul_zero] at b
  omega

/-- The native common-draw theorem specialized at the original
source bank, guard and seat targets. Its remaining arguments are
the real sampler envelopes, not compatibility equations between
independently chosen representations. -/
noncomputable abbrev sampler {β : Type} (Ebound : E≤admissionLimit X.bound.fixedDegree)
    (order : v=2*n+1) (n0 : 0<n) (a0 : 0<a)
    (rem : C.δ≤a) (kb : κ≤a) (a1 : a≤1) (k0 : 0<κ)
    (fresh : D.Sound) (same : D.Recrop U) (size : ∀ i,(F i).order≤n+1)
    (pay : 2≤(κ-C.κ)*(v:Rat)) (S : SeatPlan R v) (limits : ∀ q,(S.law q).Envelope κ M)
    (T : Fin g→Fin v→Rat) (tight : ∀ i y,T i y≤SSeat.unit v κ*((D i).terminal.length:Rat))
    (t0 : ∀ i y,0≤T i y)
    (h t d L C₀ j J : Nat) (h1 : 1≤h) (C2 : 2≤C₀) (tpos : 0<t)
    (M0 : 0≤M) (hosts : g≤2*v) (room : ∀ y,hostPinLoad X.hub y≤v)
    (low : ∀ h∈X.hub,v≤L*h.pins) :=
  X.sample_and_pay_degrees (β:=β) book Ebound
    (B.targets order n0 a0 rem kb a1 k0 fresh same size pay S limits T tight t0) B.scale
    (reserve_positive rem a1)
    (B.book_ideal_symmetric _ rfl) h t d L C₀ j J h1 C2 tpos
    (B.offer (B.targets order n0 a0 rem kb a1 k0 fresh same size pay S limits T tight t0)
      t (reserve_positive rem a1) v0 M0 (active_from_low L v0 low))
    rfl rfl M0 (Rat.le_refl (a:=M)) hosts room low

end WithSeats
end SourceDegreeBank
end BHPT.AtomPrep.AtomDecomposition.Scaffold
