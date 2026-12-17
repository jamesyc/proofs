module
public import BHPT.SmallCoreTerminalReserveRate

@[expose] public section

/-! Damage is the actual old ledger restricted to valid noncycle
regular pairs. No absent edge is postulated as reusable, and the
same degree budget bounds all head and tail lists. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies.Prescribed

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (used : List (Orientation.Arc (m+1+p)))

noncomputable def physicalDamage : Graph (m+1+p) := by
  classical
  let pred := fun e : Edge (m+1+p) => decide (Z.noncycleRegular e.low e.high ∧ e.val∈used)
  exact ⟨(Edge.complete _).filter pred,(Edge.complete_nodup _).filter pred⟩

theorem mem_physical_damage {e : Edge (m+1+p)} :
    e∈(Z.physicalDamage used).edges ↔ Z.noncycleRegular e.low e.high ∧ e.val∈used := by
  classical
  simp only [physicalDamage,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Edge.mem_complete _,h⟩⟩

theorem exact_missing {i j : Fin Z.l} (ij : i≠j) (pr : j≠cycPred i) (nx : j≠cycSucc i)
    {x y : Fin (width n R)} :
    ¬Z.pairAvailable (Z.physicalNoncycle used) i j x y↔
      (Z.physicalDamage used).Adj ((Z.regLoc i).toFun x) ((Z.regLoc j).toFun y) := by
  let x' := (Z.regLoc i).toFun x
  let y' := (Z.regLoc j).toFun y
  let ne : x'≠y' := fun eq => ij (Z.reg_addr_pairwise eq)
  let e := Edge.ofDistinct x' y' ne
  have ends : (x'=e.low ∧ y'=e.high) ∨ (x'=e.high ∧ y'=e.low) := by
    unfold e Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have witness : Z.noncycleRegular x' y' := ⟨i,j,x,y,rfl,rfl,ij,pr,nx⟩
  have real : Z.noncycleRegular e.low e.high := by
    rcases ends with h|h
    · exact h.1 ▸ h.2 ▸ witness
    · exact h.1 ▸ h.2 ▸ Z.noncycle_swap witness
  change ¬(Z.physicalNoncycle used).Adj x' y'↔_
  constructor
  · intro absent
    have was : e.val∈used := by
      classical
      apply Classical.byContradiction
      intro no
      exact absent ⟨e,(Z.mem_physical_noncycle).mpr ⟨real,no⟩,ends⟩
    exact ⟨e,(Z.mem_physical_damage used).mpr ⟨real,was⟩,ends⟩
  · intro present absent
    have old := (Z.mem_physical_damage used).mp ((Z.physicalDamage used).mem_edge_of_adj ne present)
    have fresh := (Z.mem_physical_noncycle).mp ((Z.physicalNoncycle used).mem_edge_of_adj ne absent)
    exact fresh.2 old.2

theorem edge_not_cycle {e : Edge Z.l} (em : e∈(withoutCycle Z.l).edges) :
    e.high≠cycPred e.low ∧ e.high≠cycSucc e.low := by
  have nc := (without_cycle_mem e).mp em
  have low := e.property
  change e.low.val<e.high.val at low
  have high := e.high.isLt
  constructor <;> intro eq <;> apply nc
  · have t := congrArg Fin.val eq
    change e.high.val=(if e.low.val=0 then Z.l-1 else e.low.val-1) at t
    unfold cycleEdge
    split at t <;> omega
  · have t := congrArg Fin.val eq
    change e.high.val=(if e.low.val+1=Z.l then 0 else e.low.val+1) at t
    unfold cycleEdge
    split at t <;> omega

theorem damage_degree_controls (Fcap : Nat)
    (damage : ∀ i x,(Z.physicalDamage used).degree ((Z.regLoc i).toFun x)≤Fcap)
    {e : Edge Z.l} (em : e∈(withoutCycle Z.l).edges) :
    Z.physicalDefect used e≤width n R*Fcap := by
  have wall := Z.edge_not_cycle em
  have caps := Z.missing_palette_caps (Z.physicalNoncycle used) (Z.physicalDamage used)
    e.low e.high Fcap Fcap
    (fun _ _ => (Z.exact_missing used e.low_ne_high wall.1 wall.2).mp) (damage e.low) (damage e.high)
  rw [physicalDefect,Nat.mul_comm]
  exact missing_le _ Fcap caps.2

variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {u : Nat} (K : CorrectedRows (withoutCycle Z.l) (Z.demandBeforeCycle used) (width n R) u
  (invoice (withoutCycle Z.l) C (width n R))
  (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))

theorem native_stock_cap (Fcap : Nat)
    (damage : ∀ i x,(Z.physicalDamage used).degree ((Z.regLoc i).toFun x)≤Fcap)
    (share : ∀ e∈(withoutCycle Z.l).edges,∀ i,endpoint e i→Fcap≤K.shares e i) :
    ∀ e∈(withoutCycle Z.l).edges,∀ i,endpoint e i→
      Z.physicalDefect used e≤width n R*K.shares e i :=
  fun e em i j => Nat.le_trans (Z.damage_degree_controls used Fcap damage em) (Nat.mul_le_mul_left _ (share e em i j))

theorem damage_safe_rate
    (roundRoom : (u:Rat)+(1:Rat)/2≤(width n R:Rat)/100)
    (safe : ∀ e (em : e∈(withoutCycle Z.l).edges),
      (∃ x y,(Z.physicalDamage used).Adj ((Z.regLoc e.low).toFun x) ((Z.regLoc e.high).toFun y))→
      C.safe (originalIndex (withoutCycle Z.l) e em))
    (i j : Fin Z.l) (_member : j∈firstList (withoutCycle Z.l) C i)
    (broken : ∃ x y,¬Z.pairAvailable (Z.physicalNoncycle used) i j x y)
    (e : Edge Z.l) (em : e∈(withoutCycle Z.l).edges)
    (ei : source (withoutCycle Z.l) C e=i) (ej : dest (withoutCycle Z.l) C e=j) :
    (K.shares e i:Rat)≤(49:Rat)/100*(width n R:Rat) := by
  let H := withoutCycle Z.l
  let id := originalIndex H e em
  have originalBroken : ∃ x y,¬Z.pairAvailable (Z.physicalNoncycle used) e.low e.high x y := by
    obtain ⟨x,y,fail⟩ := broken
    rcases orientation H C e with h|h
    · rw [←ei,←ej,h.1,h.2] at fail
      exact ⟨x,y,fail⟩
    · rw [←ei,←ej,h.1,h.2] at fail
      exact ⟨y,x,fun yes => fail ((Z.physicalNoncycle used).adj_symm yes)⟩
  have outside := Z.edge_not_cycle em
  obtain ⟨x,y,fail⟩ := originalBroken
  have certified := safe e em ⟨x,y,(Z.exact_missing used e.low_ne_high outside.1 outside.2).mp fail⟩
  have cap := C.rounded_safe (width n R) id certified
  have inv : invoice H C (width n R) e i=C.firstRound (width n R) id := by
    rw [←ei]
    unfold source
    rw [dite_eq_left em]
    by_cases h : C.firstLow id
    · rw [ite_eq_left h,invoice_low H C _ e em,Shares.Choice.lowRound,ite_eq_left h]
    · rw [ite_eq_right h,invoice_high H C _ e em,Shares.Choice.highRound,ite_eq_right h]
  have slack := Rat.intCast_le_intCast.mpr (K.range e i).2
  push_cast at slack
  change (K.shares e i:Rat)≤(invoice H C (width n R) e i:Rat)+(u:Rat) at slack
  rw [inv] at slack
  grind

theorem direct_pair_rate (eta : Rat) (Fcap floor : Nat)
    (b0 : 0<width n R) (ratePos : 0<eta) (rateBound : eta≤1)
    (large : 4/eps≤eta*(width n R:Rat)/2) (cleanLarge : 4≤eta*(width n R:Rat))
    (floorClean : (1-eta/2)*(width n R:Rat)≤(floor:Rat))
    (floorDamage : (1-eps/4)*(width n R:Rat)≤(floor:Rat))
    (damageSmall : (Fcap:Rat)≤eps*(eta*(width n R:Rat)/2))
    (damage : ∀ i x,(Z.physicalDamage used).degree ((Z.regLoc i).toFun x)≤Fcap)
    (share : ∀ e∈(withoutCycle Z.l).edges,∀ i,endpoint e i→eta*(width n R:Rat)≤(K.shares e i:Rat))
    (safeRate : ∀ i j,j∈firstList (withoutCycle Z.l) C i→
      (∃ x y,¬Z.pairAvailable (Z.physicalNoncycle used) i j x y)→
      ∀ e∈(withoutCycle Z.l).edges,
        source (withoutCycle Z.l) C e=i→dest (withoutCycle Z.l) C e=j→
        (K.shares e i:Rat)≤(49:Rat)/100*(width n R:Rat))
    {i j : Fin Z.l} (member : j∈firstList (withoutCycle Z.l) C i) :
    TileRates floor (Z.firstQuotas used C K i j) (Z.secondQuotas used C K i j)
      (width n R) (Z.pairAvailable (Z.physicalNoncycle used) i j) := by
  classical
  let H := withoutCycle Z.l
  let L := Z.pairAvailable (Z.physicalNoncycle used) i j
  let b := width n R
  obtain ⟨e,em,ei,ej⟩ := (mem_firstList H C).mp member
  obtain ⟨E,Em,f,s,comp,miss,ai,aj⟩ := Z.original_pair_quantities used C K member
  have same : e=E := by
    apply equality_of_endpoints (x:=i) (y:=j)
    · rcases orientation H C e with h|h
      · exact .inl ⟨ei.symm.trans h.1,ej.symm.trans h.2⟩
      · exact .inr ⟨ei.symm.trans h.1,ej.symm.trans h.2⟩
    · rcases ai with ai|ai <;> rcases aj with aj|aj
      · exact False.elim ((source_ne_dest H C e) (ei.trans (ai.trans (aj.symm.trans ej.symm))))
      · exact .inl ⟨ai,aj⟩
      · exact .inr ⟨ai,aj⟩
      · exact False.elim ((source_ne_dest H C e) (ei.trans (ai.trans (aj.symm.trans ej.symm))))
  subst E
  have bpos : 0<(b:Rat) := Rat.natCast_pos.mpr b0
  have boundF : (Fcap:Rat)≤eta*(b:Rat)/2 := by
    have pos : 0≤eta*(b:Rat)/2 := by grind
    have maxE := Rat.mul_le_mul_of_nonneg_right (show eps≤1 by decide +kernel) pos
    rw [Rat.one_mul] at maxE
    exact Rat.le_trans damageSmall maxE
  have loI := share e em i ai
  have loJ := share e em j aj
  have fits : Fcap≤K.shares e i := Rat.natCast_le_natCast.mp (by
    have pos : 0≤eta*(b:Rat) := Rat.mul_nonneg (Rat.le_of_lt ratePos) (Rat.le_of_lt bpos)
    change eta*(b:Rat)≤_ at loI
    grind)
  have usedCap := Z.damage_degree_controls used Fcap damage em
  have missFit := Nat.le_trans usedCap (Nat.mul_le_mul_left _ fits)
  have valueEq := congrArg (fun t : Nat => (t:Rat)) (Nat.sub_add_cancel missFit)
  push_cast at valueEq
  have valueCap := Rat.natCast_le_natCast.mpr usedCap
  push_cast at valueCap
  have kLow : eta*(b:Rat)/2≤(Z.firstQuotas used C K i j:Rat)/(b:Rat) := by
    apply le_div_from_mul bpos
    rw [f]
    have close := Rat.mul_le_mul_of_nonneg_left boundF (Rat.le_of_lt bpos)
    have low := Rat.mul_le_mul_of_nonneg_left loI (Rat.le_of_lt bpos)
    change (b:Rat)*((Fcap:Rat))≤(b:Rat)*(eta*(b:Rat)/2) at close
    change (b:Rat)*(eta*(b:Rat))≤_ at low
    grind
  have kHigh : (Z.firstQuotas used C K i j:Rat)/(b:Rat)≤(K.shares e i:Rat) := by
    apply div_le_from_mul bpos
    rw [f,Rat.mul_comm]
    have hint := Rat.natCast_le_natCast.mpr (Nat.sub_le (b*K.shares e i) (Z.physicalDefect used e))
    rwa [Rat.natCast_mul] at hint
  by_cases damaged : ∃ x y,¬L x y
  · apply Or.inr
    have ie : i≠j := fun eq => source_ne_dest H C e (ei.trans (eq.trans ej.symm))
    have outE : j≠cycPred i ∧ j≠cycSucc i := by
      rcases orientation H C e with re|re
      · rw [←ei,←ej,re.1,re.2]
        exact Z.edge_not_cycle em
      · rw [←ei,←ej,re.1,re.2]
        have h := Z.edge_not_cycle em
        exact ⟨fun p => h.2 (p.symm ▸ (cyc_succ_pred e.high).symm),fun p => h.1 (p.symm ▸ (cyc_pred_succ e.high).symm)⟩
    have caps := Z.missing_palette_caps (Z.physicalNoncycle used) (Z.physicalDamage used) i j
      Fcap Fcap (fun _ _ => (Z.exact_missing used ie outE.1 outE.2).mp) (damage i) (damage j)
    refine ⟨Fcap,?_,Rat.le_trans kHigh (safeRate i j member damaged e em ei ej),Rat.le_trans large kLow,
      floorDamage,?_,?_,caps.1,caps.2⟩
    · have a := Rat.mul_pos ratePos bpos
      change 0<(Z.firstQuotas used C K i j:Rat)/(b:Rat)
      grind
    · rw [s]
      omega
    · exact Rat.le_trans damageSmall (Rat.mul_le_mul_of_nonneg_left kLow (show 0≤eps by decide +kernel))
  · have all : ∀ x y,L x y := fun x y => Classical.byContradiction (fun no => damaged ⟨x,y,no⟩)
    apply Or.inl
    have compRat := congrArg (fun a : Nat => (a:Rat)) comp
    push_cast at compRat
    refine ⟨eta,Rat.le_of_lt ratePos,rateBound,cleanLarge,floorClean,Rat.le_trans kHigh ?_,?_,all⟩
    · change eta*(b:Rat)≤_ at loJ
      grind
    · rw [s]
      omega

end BHPT.SmallCore.Regular.Layout
