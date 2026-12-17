module
public import BHPT.SmallCoreTerminalPanelMass

@[expose] public section

/-! Invoke both terminal algorithms with the corrected integer shares
and the actual panel reserve, preserving the physical count throughout. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies Prescribed BlockEligibility

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (used : List (Orientation.Arc (m+1+p)))
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {u : Nat} (K : CorrectedRows (withoutCycle Z.l) (Z.demandBeforeCycle used) (width n R) u
  (invoice (withoutCycle Z.l) C (width n R))
  (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))
variable (l3 : 3≤Z.l) (room : Z.PanelRoom)

noncomputable abbrev firstQuotas :=
  firstBill (withoutCycle Z.l) C (width n R) K.shares (Z.physicalDefect used)

noncomputable abbrev secondQuotas :=
  secondShare (withoutCycle Z.l) C K.shares

noncomputable def secondTotal (i : Fin Z.l) :=
  mass (secondList (withoutCycle Z.l) C i) (fun j => Z.secondQuotas used C K j i)

def intactSize (i : Fin Z.l) :=
  reserveSize (exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))-Z.allowance

theorem corrected_row_exact (i : Fin Z.l) :
    mass (firstList (withoutCycle Z.l) C i) (Z.firstQuotas used C K i)+
      width n R*Z.secondTotal used C K i=(Z.suffixPanel K.cycle l3 used room i).remainder.length := by
  have bill := bill_row_split (withoutCycle Z.l) C (width n R) K.shares (Z.physicalDefect used) K.offPair i
  have eq := K.exact i
  have real := Z.suffix_demand_measured K.cycle l3 used room i
  change mass (firstList (withoutCycle Z.l) C i) (Z.firstQuotas used C K i)+
    width n R*Z.secondTotal used C K i=_ at bill
  omega

theorem original_pair_quantities {i j : Fin Z.l} (member : j∈firstList (withoutCycle Z.l) C i) :
    ∃ e∈(withoutCycle Z.l).edges,
      Z.firstQuotas used C K i j=width n R*K.shares e i-Z.physicalDefect used e ∧
      Z.secondQuotas used C K i j=K.shares e j ∧
      K.shares e i+K.shares e j=width n R ∧
      Z.physicalDefect used e=missingMass (Z.pairAvailable (Z.physicalNoncycle used) i j) ∧
      endpoint e i ∧ endpoint e j := by
  let H := withoutCycle Z.l
  obtain ⟨e,em,a,b⟩ := (mem_firstList H C).mp member
  have fst := pair_value H C (f:=fun e => width n R*K.shares e (source H C e)-Z.physicalDefect used e) em
  have snd := pair_value H C (f:=fun e => K.shares e (dest H C e)) em
  change Z.firstQuotas used C K (source H C e) (dest H C e)=_ at fst
  change Z.secondQuotas used C K (source H C e) (dest H C e)=_ at snd
  rw [a,b] at fst snd
  refine ⟨e,em,fst,snd,?_,?_,?_⟩
  · rcases orientation H C e with h|h
    · rw [←a,←b,h.1,h.2]
      exact K.contrary e
    · rw [←a,←b,h.1,h.2,Nat.add_comm]
      exact K.contrary e
  · unfold physicalDefect
    rcases orientation H C e with h|h
    · rw [←a,←b,h.1,h.2]
    · rw [←a,←b,h.1,h.2,Z.same_pair_missing _ e.low e.high]
  · rcases orientation H C e with h|h
    · exact ⟨.inl (a.symm.trans h.1),.inr (b.symm.trans h.2)⟩
    · exact ⟨.inr (a.symm.trans h.1),.inl (b.symm.trans h.2)⟩

theorem actual_first_size {i j : Fin Z.l} (member : j∈firstList (withoutCycle Z.l) C i)
    (stock : ∀ e∈(withoutCycle Z.l).edges,∀ x,endpoint e x→
      Z.physicalDefect used e≤width n R*K.shares e x) :
    let L := Z.pairAvailable (Z.physicalNoncycle used) i j
    Z.firstQuotas used C K i j+width n R*Z.secondQuotas used C K i j=
      mass (List.finRange (width n R)) (fun y => (palette L y).length) := by
  obtain ⟨e,em,f,s,c,d,a,_⟩ := Z.original_pair_quantities used C K member
  dsimp only
  rw [f,s,d]
  exact native_pair_bill _ _ _ c (d ▸ stock e em i a)

theorem layout_comprehensive (i j : Fin Z.l) (ij : i≠j) (pr : j≠cycPred i) (nx : j≠cycSucc i) :
    j∈firstList (withoutCycle Z.l) C i ∨ i∈firstList (withoutCycle Z.l) C j := by
  apply adjacent_covered (withoutCycle Z.l) C
  exact all_not_cycle_adjacent i j (by simp [ij.symm,pr,nx])

theorem complete_terminal
    (colors floor : Fin Z.l→Nat)
    (reserveFit : ∀ i,Z.secondTotal used C K i≤Z.intactSize i)
    (degreeG : ∀ i x,(Z.suffixDemand K.cycle l3 used room i).leftDegree x≤Z.secondTotal used C K i+colors i)
    (degreeT : ∀ i x,(Z.suffixDemand K.cycle l3 used room i).rightDegree x≤Z.secondTotal used C K i+colors i)
    (layers : ∀ i,colors i*floor i+colors i≤mass (firstList (withoutCycle Z.l) C i) (Z.firstQuotas used C K i))
    (paint : ∀ i j,j∈firstList (withoutCycle Z.l) C i→∀ ids,
      let H := (Z.suffixDemand K.cycle l3 used room i).restrict ids
      let L := Z.pairAvailable (Z.physicalNoncycle used) i j
      ids.length=Z.firstQuotas used C K i j→
      (∀ x,H.leftDegree x*floor i≤Z.firstQuotas used C K i j+2*floor i)→
      (∀ x,H.rightDegree x*floor i≤Z.firstQuotas used C K i j+2*floor i)→
      ∃ P : Paint H.swapSides L,∀ y,(secondHeads L P y).length=Z.secondQuotas used C K i j) :
    Nonempty (Z.TerminalCross K.cycle l3 used room) := by
  classical
  let H := withoutCycle Z.l
  let first := firstList H C
  let second := secondList H C
  let share := Z.secondQuotas used C K
  let bill := Z.firstQuotas used C K
  let originals i := Z.suffixDemand K.cycle l3 used room i
  let d i := Z.secondTotal used C K i
  have r (i : Fin Z.l) : ∃ R : (originals i).Reserve (Z.intactSize i), True := by
    have ok := (Z.suffixPanel K.cycle l3 used room i).actual_reserve (Z.intactSize i) (by
      unfold intactSize
      rw [show (Z.suffixPanel K.cycle l3 used room i).heads.length=Z.allowance
        from Z.cycle_heads_length i]
      exact Nat.le_refl _)
    obtain ⟨R,_⟩ := ok
    exact ⟨R,True.intro⟩
  let Rsv i := Classical.choose (r i)
  have data (i : Fin Z.l) :
      FirstRowsData (originals i) (Z.intactSize i) (d i) (colors i) (floor i) (Rsv i) (first i) (bill i) := by
    have measured := Z.corrected_row_exact used C K l3 room i
    have len := (Rsv i).first_length (d i) (reserveFit i)
    change (mass (first i) (bill i))+width n R* d i=_ at measured
    change ((Rsv i).first (d i)).length+width n R*d i=
      (Z.suffixPanel K.cycle l3 used room i).remainder.length at len
    have paid : mass (first i) (bill i)=((Rsv i).first (d i)).length := by omega
    have dg := (Rsv i).first_degrees (d i) (reserveFit i)
    exact ⟨paid,fun x => by
      have z := dg.1 x
      have w := degreeG i x
      change (originals i).leftDegree x≤d i+colors i at w
      omega,
      fun x => by
        have z := dg.2 x
        have w := degreeT i x
        change (originals i).rightDegree x≤d i+colors i at w
        omega,paid ▸ layers i⟩
  have ready (i : Fin Z.l) := author_tiles (originals i) (Rsv i) (first i) (bill i) (share i)
    (fun j => Z.pairAvailable (Z.physicalNoncycle used) i j) ((directions H C).fwd i) (data i) (paint i)
  exact Z.author_cross K.cycle l3 used room first second share (directions H C)
    (Z.layout_comprehensive C) (fun i => Classical.choose (ready i)) Rsv reserveFit
    (fun i => Classical.choose_spec (ready i))

end BHPT.SmallCore.Regular.Layout
