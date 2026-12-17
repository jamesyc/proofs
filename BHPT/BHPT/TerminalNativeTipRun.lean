module
public import BHPT.TerminalNativeHostCap
public import BHPT.AtomDecompAWcolor

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
variable {R : D.Expansion} {X : U.Scaffold v} (J : TipBook R X n)
variable {C : SColorScale}

/-- The actual tip book and the canonical bank define one tape.
The old edges, occupied seats, and radius are not separate inputs. -/
def sourceTape (B : X.SourceDegreeBank J.book C)
    (stock : C.stock=(rosterLoadProfile X.hub n J.v0).stock)
    (rem : C.δ≤J.b) (pay : 2≤(J.κ-C.κ)*(v:Rat))
    (amount : (D.idList.length:Rat)=C.leaf*(n:Rat)*(v:Rat)) :
    Tape J B.bank C :=
  ⟨X.skeletonEdges,X.occupied,X.bound.radius,B.lines,B.mass,stock,rem,pay,amount⟩

theorem source_host_capacity {B : NativeBank v g} (S : Tape J B C)
    (fit : Fits n F) (k A : Nat) (k0 : 0<k) (nA : n≤A*k)
    (floor : ∀ i x,x∈(U i).hubs→k≤((U i).pins x).length)
    (few : 2*(admissionLimit A:Rat)≤C.leaf*(v:Rat)) :
    (∀ y,hostPinLoad X.hub y≤v) ∧ (∀ h∈X.hub,k≤h.pins) := by
  have θ0 : 0<C.leaf := by have a := C.term0; have e := C.ε0; grind
  have h := X.cap_from_named_terminals J.sound J.same fit J.order J.n0 k0 nA
    floor C.leaf θ0 (by rw [S.amount]; exact Rat.le_refl) few
  refine ⟨fun y =>Nat.le_trans (h.1 y) ?_,h.2⟩
  rw [J.order]
  omega

/-- The calibrated common draw now uses literally the seat profiles
of the tip book, its exact terminal stock and the checked host cap.
No free target array or occupancy forecast may be substituted. -/
noncomputable abbrev sourceSampler {β : Type} (B : X.SourceDegreeBank J.book C)
    (stock : C.stock=(rosterLoadProfile X.hub n J.v0).stock)
    (rem : C.δ≤J.b) (pay : 2≤(J.κ-C.κ)*(v:Rat))
    (amount : (D.idList.length:Rat)=C.leaf*(n:Rat)*(v:Rat))
    (fit : Fits n F) (k A : Nat) (k0 : 0<k) (nA : n≤A*k)
    (floor : ∀ i x,x∈(U i).hubs→k≤((U i).pins x).length)
    (few : 2*(admissionLimit A:Rat)≤C.leaf*(v:Rat))
    (Ebound : J.a≤admissionLimit X.bound.fixedDegree)
    (h t d L C₀ j l : Nat) (h1 : 1≤h) (C2 : 2≤C₀) (tpos : 0<t)
    (M0 : 0≤J.M) (hosts : g≤2*v) (hostLow : v≤L*k) :=
  B.sampler (β:=β) Ebound J.order J.n0 J.b0 rem J.margin J.b1 J.k0
    J.sound J.same J.size pay J.seat J.bounded J.plan.target J.tight J.plan.target_nonneg
    h t d L C₀ j l h1 C2 tpos M0 hosts
    (J.source_host_capacity (J.sourceTape B stock rem pay amount) fit k A k0 nA floor few).1
    (fun x xm=>Nat.le_trans hostLow (Nat.mul_le_mul_left L
      ((J.source_host_capacity (J.sourceTape B stock rem pay amount) fit k A k0 nA floor few).2 x xm)))

end BHPT.AtomPrep.AtomDecomposition.TipBook
