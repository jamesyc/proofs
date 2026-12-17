module
public import BHPT.AtomBulkFinishPaid
public import BHPT.Rooting

@[expose] public section

/-! # Pointwise multiplier at frozen physical and slot addresses

A cylinder keeps exactly those factors whose two endpoints are fixed.
This is an identity on the original exposure tape.  There is no new
independent sampling of a color, and no division by the *conditional*
mean of a partially exposed address.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern

variable {v g c : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {J : BulkMenu S P}

def keyPort (x y : Name v g) : Option (NativePort v g) :=
  match x,y with
  | .inl u,.inl w => if e : u≠w then some (physicalPort (Edge.ofDistinct u w e)) else none
  | .inl u,.inr i => some (guestSlotPort i u)
  | .inr i,.inl u => some (guestSlotPort i u)
  | .inr _,.inr _ => none

theorem keyPort_left (a : NativePort v g) :
    keyPort (atomPair (literalPort a)).1 (atomPair (literalPort a)).2=some a := by
  cases h : literalPort a with
  | inl t =>
    change (if e : t.low≠t.high then some (physicalPort (Edge.ofDistinct t.low t.high e)) else none)=_
    rw [dite_eq_left t.low_ne_high,t.canonical_low_high]
    exact congrArg some (literal_port_inj ((physical_port_literal t).trans h.symm))
  | inr t =>
    obtain ⟨i,y⟩ := t
    exact congrArg some (literal_port_inj ((guest_slot_literal i y).trans h.symm))

theorem keyPort_right (a : NativePort v g) :
    keyPort (atomPair (literalPort a)).2 (atomPair (literalPort a)).1=some a := by
  cases h : literalPort a with
  | inl t =>
    change (if e : t.high≠t.low then some (physicalPort (Edge.ofDistinct t.high t.low e)) else none)=_
    rw [dite_eq_left (Ne.symm t.low_ne_high),t.canonical_high_low]
    exact congrArg some (literal_port_inj ((physical_port_literal t).trans h.symm))
  | inr t =>
    obtain ⟨i,y⟩ := t
    exact congrArg some (literal_port_inj ((guest_slot_literal i y).trans h.symm))

variable (P) (st : BulkStatus v g) (σ : BulkTape v g c)

noncomputable def rawFactor (a : NativePort v g) (w : Fin c) : Rat :=
  BulkSlice.BulkPaintRead st σ P (a,w)/P.density (a,w)

noncomputable def frozenFactor (w : Fin c) : Tip v g→Tip v g→Rat
  | .inl u,.inl b => match keyPort u b with
    | some a => rawFactor P st σ a w
    | none => 0
  | _,_ => 1

noncomputable def slotFactor (w : Fin c) (i : Fin g) (y : Fin v) : Rat :=
  rawFactor P st σ (guestSlotPort i y) w

/-- This is zero on the diagonal; an actual legal frozen edge never
uses that case. The physical address canonically forgets orientation. -/
noncomputable def edgeFactor (w : Fin c) (y z : Fin v) : Rat :=
  frozenFactor P st σ w (.inl (.inl y)) (.inl (.inl z))

theorem edgeFactor_of_ne (w : Fin c) (y z : Fin v) (d : y≠z) :
    edgeFactor P st σ w y z=rawFactor P st σ (physicalPort (Edge.ofDistinct y z d)) w := by
  simp only [edgeFactor,frozenFactor,keyPort,dite_eq_left d]

theorem keyPort_on_probe (p : ActiveProbe v g c) (a b : Name v g) (X : Trace v)
    (u : p.u=.inl a) (t : p.w=.inl b) (l : p.genuine X) :
    keyPort a b=some (p.addr X) := by
  obtain ⟨a',b',ua,tb,k⟩ := l
  rw [u,readTip] at ua
  rw [t,readTip] at tb
  have e₁ := Option.some.inj ua
  have e₂ := Option.some.inj tb
  rw [e₁,e₂]
  rcases k with k|k
  · have q := keyPort_left (p.addr X)
    rwa [k] at q
  · have q := keyPort_right (p.addr X)
    rwa [k] at q

theorem probe_fixed_rate (p : ActiveProbe v g c) (X : Trace v) (legal : p.genuine X) :
    frozenFactor P st σ p.color p.u p.w=
      if p.moving.isNone then rawFactor P st σ (p.addr X) p.color else 1 := by
  cases e : p.moving with
  | none =>
    obtain ⟨a,b,u,w⟩ := p.frozen e
    rw [u,w,frozenFactor,keyPort_on_probe p a b X u w legal]
    rfl
  | some i =>
    rcases p.used e with b|b
    · rw [b];cases p.w <;> rfl
    · rw [b]
      cases p.u <;> rfl

private theorem probe_product (X : Trace v) (L : List (ActiveProbe v g c))
    (ok : ∀ p∈L,p.genuine X) :
    let A := (L.filter fun t => t.moving.isNone).map (fun t => (t.addr X,t.color))
    (A.map (BulkSlice.BulkPaintRead st σ P)).prod / (A.map P.density).prod=
      (L.map fun t => frozenFactor P st σ t.color t.u t.w).prod := by
  induction L with
  | nil => change (1:Rat)/1=1;exact Rat.mul_inv_cancel 1 (by decide)
  | cons p L ih =>
    specialize ih (fun t h => ok t (List.mem_cons_of_mem _ h))
    dsimp only at ih ⊢
    rw [List.map_cons,List.prod_cons,probe_fixed_rate P st σ p X (ok p (List.mem_cons_self ..)),
      List.filter_cons]
    cases e : p.moving.isNone with
    | false => simpa only [Bool.false_eq_true,ite_false,Rat.one_mul] using ih
    | true =>
      simp only [ite_true,List.map_cons,List.prod_cons,rawFactor,←ih,Rat.div_def,Rat.inv_mul_rev]
      grind

namespace BulkMenu
variable {P}
variable (J : BulkMenu S P)

/-- Prices on a cylinder determined purely by the specified positions;
the extension witness does not enter either product. -/
noncomputable def slotVector (H : BulkPattern v) (x : Fin S.free) : Rat :=
  frozenFactor P st σ (J.slot x) (.inl (.inr S.guest)) (localTip (locate H x.val))

noncomputable def edgeVector (H : BulkPattern v) (e : LocalEdge S) : Rat :=
  frozenFactor P st σ (J.edge e) (nodeTip S H e.low) (nodeTip S H e.high)

noncomputable def toll (H : BulkPattern v) : Rat :=
  ((List.finRange S.free).map (J.slotVector st σ H)).prod *
  (S.graph.edges.map (J.edgeVector st σ H)).prod

end BulkMenu

variable {P}

private theorem ticket_mul (A B : List Rat) : (A++B).prod=A.prod*B.prod := by
  induction A with
  | nil => rw [List.nil_append,List.prod_nil,Rat.one_mul]
  | cons a A ih =>
    rw [List.cons_append,List.prod_cons,List.prod_cons,ih,Rat.mul_assoc]

theorem BulkSlice.toll (C : BulkSlice J) : C.ratio st σ=J.toll st σ C.shape := by
  have q := probe_product P st σ C.witness C.probes (C.probes_law C.size C.legal)
  change C.ratio st σ = (C.probes.map fun t => frozenFactor P st σ t.color t.u t.w).prod at q
  rw [q,BulkMenu.toll,BulkSlice.probes,List.map_append,ticket_mul,
    List.map_map,List.map_map]
  apply congrArg (_*·)
  change (S.graph.edges.attach.map fun e => J.edgeVector st σ C.shape e.val).prod=_
  rw [List.attach_map_val]

theorem BulkSlice.priced (C : BulkSlice J) {p : Rat} (R : List (RevealStep v p))
    (length : R.length=S.free) (law : J.ideal.mass=BulkPrior.point R) :
    C.ratio st σ*C.uncut=
      C.scale*(J.toll st σ C.shape*price R C.shape) := by
  rw [C.toll,C.uncut_on_words,law]
  unfold price
  rw [length]
  rw [←Rat.mul_assoc,Rat.mul_comm _ C.scale,Rat.mul_assoc]

end BHPT.AtomPrep.PinMerge
