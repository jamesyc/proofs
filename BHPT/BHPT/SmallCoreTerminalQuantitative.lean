module
public import BHPT.SmallCoreTerminalCorrected

@[expose] public section

/-! Eliminate the final abstract paint supplier. Bounds are stated on
the actual corrected load and actual missing left/right address sets,
and the proof invokes the existing certified clean/damaged routines. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies Prescribed

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (used : List (Orientation.Arc (m+1+p)))
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {u : Nat} (K : CorrectedRows (withoutCycle Z.l) (Z.demandBeforeCycle used) (width n R) u
  (invoice (withoutCycle Z.l) C (width n R))
  (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))
variable (l3 : 3≤Z.l) (room : Z.PanelRoom)

def TileRates (floor f s b : Nat) (L : Fin b→Fin b→Prop) : Prop :=
  let k := (f:Rat)/(b:Rat)
  (∃ margin : Rat, 0≤margin ∧ margin≤1 ∧ 4≤margin*(b:Rat) ∧
    (1-margin/2)*(b:Rat)≤(floor:Rat) ∧ k≤(1-margin)*(b:Rat) ∧
    s≤b ∧ ∀ x y,L x y) ∨
  (∃ F,0<k ∧ k≤(49:Rat)/100*(b:Rat) ∧ 4/eps≤k ∧
    (1-eps/4)*(b:Rat)≤(floor:Rat) ∧ s+F≤b ∧ (F:Rat)≤eps*k ∧
    (∀ x,(forbiddenColors L x).length≤F) ∧ (∀ y,(forbiddenSide L y).length≤F))

theorem paint_actual {b t floor f s : Nat} (H : BipartiteCopies b b t) (L : Fin b→Fin b→Prop)
    (b0 : 0<b) (rates : TileRates floor f s b L) (len : t=f)
    (left : ∀ x,H.leftDegree x*floor≤f+2*floor)
    (right : ∀ x,H.rightDegree x*floor≤f+2*floor)
    (stock : f+b*s=mass (List.finRange b) (fun y => (palette L y).length)) :
    ∃ P : Paint H.swapSides L,∀ y,(secondHeads L P y).length=s := by
  let k := (f:Rat)/(b:Rat)
  have bpos := Rat.natCast_pos.mpr b0
  have ratio : (t:Rat)=(b:Rat)*k := by
    unfold k
    rw [len,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt bpos)]
  have k0 : 0≤k := Rat.le_of_mul_le_mul_left (show (b:Rat)*0≤(b:Rat)*k by
    rw [Rat.mul_zero,←ratio]
    exact Rat.natCast_nonneg) bpos
  have left' : ∀ x,H.swapSides.leftDegree x*floor≤t+2*floor := fun x => len.symm ▸ right x
  have right' : ∀ x,H.swapSides.rightDegree x*floor≤t+2*floor := fun x => len.symm ▸ left x
  rcases rates with ⟨margin,m0,m1,big,close,upper,room,clean⟩|⟨F,kpos,thin,big,close,room,sparse,tail,head⟩
  · have st := pair_stock L
    rw [clean_stock L clean,Nat.add_zero] at st
    have size : t+b*s=b*b := by rw [len,stock,st]
    have eq : L=(fun _ _ => True) := by
      funext x y
      exact propext ⟨fun _ => True.intro,fun _ => clean x y⟩
    rw [eq]
    obtain ⟨P,_,h⟩ := undamaged_chunk_first H.swapSides k margin floor s b0 k0 m0 m1
      big close upper ratio room size left' right'
    exact ⟨P,h⟩
  · obtain ⟨P,_,h⟩ := damaged_chunk_first H.swapSides L k floor s F b0 kpos thin big close
      ratio (len.symm ▸ stock) room sparse left' right' tail head
    exact ⟨P,h⟩

theorem invoke_terminal
    (colors floor : Fin Z.l→Nat) (b0 : 0<width n R)
    (reserveFit : ∀ i,Z.secondTotal used C K i≤Z.intactSize i)
    (degreeG : ∀ i x,(Z.suffixDemand K.cycle l3 used room i).leftDegree x≤Z.secondTotal used C K i+colors i)
    (degreeT : ∀ i x,(Z.suffixDemand K.cycle l3 used room i).rightDegree x≤Z.secondTotal used C K i+colors i)
    (layers : ∀ i,colors i*floor i+colors i≤mass (firstList (withoutCycle Z.l) C i) (Z.firstQuotas used C K i))
    (stock : ∀ e∈(withoutCycle Z.l).edges,∀ x,endpoint e x→
      Z.physicalDefect used e≤width n R*K.shares e x)
    (rates : ∀ i j,j∈firstList (withoutCycle Z.l) C i→
      TileRates (floor i) (Z.firstQuotas used C K i j) (Z.secondQuotas used C K i j)
        (width n R) (Z.pairAvailable (Z.physicalNoncycle used) i j)) :
    Nonempty (Z.TerminalCross K.cycle l3 used room) := by
  apply Z.complete_terminal used C K l3 room colors floor reserveFit degreeG degreeT layers
  intro i j m ids
  dsimp only
  intro len a b
  exact paint_actual _ _ b0 (rates i j m) len a b (Z.actual_first_size used C K m stock)

end BHPT.SmallCore.Regular.Layout
