module
public import BHPT.AtomDecompZmean

@[expose] public section

/-! A role runs on the same column whether it sees a boundary wire
or not. Only the last free position activates a physical edge; the
other branch has empty wire list with the same spatial veto. -/
namespace BHPT.AtomPrep.PinMerge.BulkDemand
open Coins Nibble Binary PinColor BulkPattern
variable {g v c r : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {A : BulkHubOffer P H} {I : BulkInk c} {S : AtomTemplate v g} {p ρ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c} {home : Fin g→Fin v→Prop}
    {L : BulkLocal S P I home r p ρ} {Q : BulkGround home r}
    (T : BulkDemand L Q st σ) (U : InkSupply P I Q ρ) (small : ρ≤1)

def tipLink : BulkLink P where
  target := T.pivot
  ink := I.ordinaryEdge
  ban := (pins T.shape).flatMap fun y => Q.banned (.inl y)
  loop := List.mem_flatMap.mpr ⟨_,T.hit,Q.inside _ _ (radius_self _ _ _)⟩
  floor := ρ
  floor0 := L.rate
  floor1 := small
  supply u m d := U.edge T.pivot u ((Q.reverse_clear _ _).mpr m _ T.hit) d I.ordinaryEdge (.inl rfl)

def leading := decide (T.position+1=S.free)

theorem tip_clear (u) : u∉(T.tipLink U small).ban ↔ Q.clear (pins T.shape) u :=
  (Q.reverse_clear _ u).symm

variable (D : BulkSelection A) (h : {h // h∈H})
    (hs : st=BulkGauge.state P D.d D.k D.ω) (ht : σ=D.σ)

include hs ht in
theorem source_paid :
    D.paid (T.tipLink U small) T.leading (unitPrice L.root L.trials T.shape) = T.source := by
  classical
  funext u
  unfold BulkSelection.paid BulkLink.multiplier BulkLink.cut
  rw [←hs,←ht]
  have e : ((T.tipLink U small).target)=T.pivot := rfl
  have a : ((T.tipLink U small).ink)=I.ordinaryEdge := rfl
  rw [e,a]
  by_cases w : Q.clear (pins T.shape) u
  · rw [ite_eq_left ((T.tip_clear U small u).mpr w),source,ite_eq_left w]
    simp only [leading,decide_eq_true_eq,fuel,Rat.mul_comm]
  rw [ite_eq_right (fun m => w ((T.tip_clear U small u).mp m)),source,
    ite_eq_right w,Rat.zero_mul]

theorem reference_eq (eq : A.profile h.val.site=L.source.first) :
    BulkLink.reference A h.val (unitPrice L.root L.trials T.shape) = T.target := by
  unfold BulkLink.reference anchorSum target unitAverage EdgeLaw.onHost
  rw [eq]

variable (α : Rat) (α0 : 0≤α) (rate : (v:Rat)*p≤α)

def probe : BulkTip P h.val :=
  BulkSelection.roleTest h (T.tipLink U small) T.leading L.root L.trials α
    T.shape L.positive T.size α0 rate

theorem probe_length (u : Fin v) :
    ((T.probe U small h α α0 rate).layer u).length≤1 := by
  change ((T.tipLink U small).layer T.leading u).length≤1
  unfold BulkLink.layer
  split
  · split <;> simp
  · simp

theorem blank_layer (late : T.position+1≠S.free) (u : Fin v) :
    (T.probe U small h α α0 rate).layer u=[] := by
  change (T.tipLink U small).layer T.leading u=[]
  simp [BulkLink.layer,leading,late]

end BHPT.AtomPrep.PinMerge.BulkDemand
