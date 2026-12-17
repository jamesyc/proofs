module
public import BHPT.SmallCoreTerminalShareMargin

@[expose] public section

/-! One C-late terminal interface joins the real Case C geometry,
exact previous payments, the affine safe choice used by the ordinary
forest, and the existing checked integer-flow and coloring algorithms. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies.Prescribed BlockEligibility

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def terminalMean (i : Fin Z.l) : Rat :=
  exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)

noncomputable def terminalBase (e : Fin (withoutCycle Z.l).edges.length) : Rat :=
  loadShare (withoutCycle Z.l) Z.terminalMean ((Z.l:Rat)*(width n R:Rat)) e

structure TerminalNumerics (u rate Fcap : Nat) (mu eta rho baseError : Rat) : Prop where
  l4 : 4≤Z.l
  widthPositive : 0<width n R
  smallWidth : 10000000*width n R≤n
  totalWidth : Z.l*width n R≤2*n+1
  muPositive : 0<mu
  muBound : mu≤(11:Rat)/25
  loadSpan : ∀ i j,Z.terminalMean i-Z.terminalMean j≤
      ((1:Rat)/2-mu)*((Z.l:Rat)*(width n R:Rat))
  meanLow : -(baseError-3*(width n R:Rat))≤
    (width n R:Rat)*(Z.l:Rat)/2-rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)
  meanHigh : (width n R:Rat)*(Z.l:Rat)/2-rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)≤baseError
  meanTiny : baseError≤(n:Rat)/1000
  etaPositive : 0<eta
  etaBound : eta≤1
  rhoPositive : 0<rho
  rhoClean : rho≤eta/2
  rhoDamage : rho≤eps/4
  layersWide : 4≤rho*(width n R:Rat)
  tileWide : 4/eps≤eta*(width n R:Rat)/2
  cleanWide : 4≤eta*(width n R:Rat)
  initialMargin : (Fcap:Rat)+(u:Rat)+(1:Rat)/2≤(width n R:Rat)*mu
  finalMargin : eta*(width n R:Rat)+(u:Rat)+(1:Rat)/2≤(width n R:Rat)*mu
  safeCorrection : (u:Rat)+(1:Rat)/2≤(width n R:Rat)/100
  totalCorrection : ((u:Rat)+(1:Rat)/2)*(Z.l:Rat)≤(n:Rat)/100
  damageTiny : (Fcap:Rat)≤eps*(eta*(width n R:Rat)/2)
  cutRoom : rate≤u*(Z.l/2-2)
  correctionBudget : ∀ i,δ*Z.terminalMean i+(Z.allowance:Rat)+baseError+
      (width n R:Rat)/25+(Z.l:Rat)/2+(Fcap:Rat)≤(rate:Rat)
  layerBudget : ∀ i,let t := Z.terminalMean i
    let e := δ*t+(Z.allowance:Rat)
    0≤e ∧ e≤rho*((7:Rat)/20*t)/16
  cyclicWidth : ∀ i,2*(width n R:Rat)≤Z.terminalMean i-(δ*Z.terminalMean i+(Z.allowance:Rat))

theorem terminal_kernel_unit {u rate d : Nat} {mu eta rho err : Rat}
    (Rdy : Z.TerminalNumerics u rate d mu eta rho err) :
    (∀ e,0≤Z.terminalBase e) ∧ (∀ e,Z.terminalBase e≤1) := by
  have lpos : 0<(Z.l:Rat) := Rat.natCast_pos.mpr (by have h := Rdy.l4; omega)
  have bpos : 0<(width n R:Rat) := Rat.natCast_pos.mpr Rdy.widthPositive
  exact baseline_unit Z.terminalMean (width n R) mu (Rat.le_of_lt Rdy.muPositive)
    Rdy.loadSpan (Rat.mul_pos lpos bpos)

variable (used : List (Orientation.Arc (m+1+p)))
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)

structure TerminalPhysical (Fcap : Nat) : Prop where
  cycleClear : ∀ i x y,Orientation.name ((Z.regLoc i).toFun x,(Z.regLoc (cycSucc i)).toFun y)∉used
  fringeDone : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈used
  insideDone : ∀ i x y,x≠y→Orientation.name ((Z.regLoc i).toFun x,(Z.regLoc i).toFun y)∈used
  priorND : used.Nodup
  priorReal : ∀ x∈used,∃ e : Edge (m+1+p),e.val=x
  priorInvoice : used.length+Series (fun i =>
      (SampleFactorial.Tickets.residualIDs (Z.regRow i).paid.core.frames
        ((Z.regRow i).paid.paid.map Prod.fst)).length)=(Edge.complete (m+1+p)).length
  damageDegree : ∀ i x,(Z.physicalDamage used).degree ((Z.regLoc i).toFun x)≤Fcap
  damageSafe : ∀ e (em : e∈(withoutCycle Z.l).edges),
    (∃ x y,(Z.physicalDamage used).Adj ((Z.regLoc e.low).toFun x) ((Z.regLoc e.high).toFun y))→
      C.safe (originalIndex (withoutCycle Z.l) e em)

theorem terminal_complete_given_verified_prior {u rate Fcap : Nat} {mu eta rho baseError : Rat}
    (num : Z.TerminalNumerics u rate Fcap mu eta rho baseError)
    (prior : Z.TerminalPhysical used C Fcap)
    (scale : Scale n R δ) (accepted : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    (oldNonregular : List (Orientation.Arc (m+1+p)))
    (split : ∀ {D : Fin Z.l→Int} (A : CycleChoice D (width n R))
      (l3 : 3≤Z.l) (room : Z.PanelRoom),
      (oldNonregular++(List.finRange Z.l).flatMap (Z.terminalInternalNames A l3 used room)).Perm used) :
    let regular i := BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len
    ∃ E : (i : Fin Z.l)→(j : Fin (width n R))→Edge.Embedding ((regular i) j).order (m+1+p),
      (∀ i j x,x∈((Z.regRow i).paid.core.frames j).live→
        (E i j).toFun x=(Z.regLoc i).toFun (((Z.regRow i).paid.core.frames j).placed.image x)) ∧
      (oldNonregular++(List.finRange Z.l).flatMap (fun i =>
        (Leaf.occurrences (regular i)).map (fun a => (Edge.map (E i a.1) a.2).val))).Perm
          ((Edge.complete (m+1+p)).map Subtype.val) := by
  let H := withoutCycle Z.l
  let b := width n R
  let S := nativeShares H Z.terminalBase lo hi
  have l3 : 3≤Z.l := Nat.le_trans (by decide) num.l4
  have lp : 0<(Z.l:Rat) := Rat.natCast_pos.mpr (by omega)
  have bp : 0<(b:Rat) := Rat.natCast_pos.mpr num.widthPositive
  have blp := Rat.mul_pos lp bp
  have room : Z.PanelRoom := fun i => (Z.unspent scale accepted thin cheap (Z.reg_mem i)).1
  have kern := kernel_unit Z.terminalMean b mu (Rat.le_of_lt num.muPositive) num.loadSpan blp
  have limits (j : Fin H.edges.length) : mu≤Z.terminalBase j ∧ mu≤1-Z.terminalBase j := by
    have pair := kern (H.edges.get j).low (H.edges.get j).high
    change mu≤Z.terminalBase j ∧ Z.terminalBase j≤1-mu at pair
    exact ⟨pair.1,by grind⟩
  have base (i : Fin Z.l) :
      Z.terminalMean i-baseError≤(b:Rat)*rowMass (S.row i) S.incBase ∧
      (b:Rat)*rowMass (S.row i) S.incBase≤Z.terminalMean i+baseError := by
    have h := baseline_load_distance Z.terminalMean b (lo:=lo) (hi:=hi) (by omega) num.widthPositive i
      (fun j => let p := kern i j; ⟨Rat.le_trans (Rat.le_of_lt num.muPositive) p.1,
        Rat.le_trans p.2 (by have h := num.muPositive; grind)⟩)
    change _≤(b:Rat)*rowMass (S.row i) S.incBase ∧ (b:Rat)*rowMass (S.row i) S.incBase≤_ at h
    have lower := num.meanLow
    have upper := num.meanHigh
    exact ⟨Rat.le_trans (by grind) h.1,Rat.le_trans h.2 (by grind)⟩
  have mass := Z.physical_mass_conservation l3 used room num.widthPositive prior.cycleClear
    prior.fringeDone prior.insideDone prior.priorND prior.priorReal prior.priorInvoice
  let stub : CycleChoice (fun _ : Fin Z.l => 0) b := ⟨fun _ => 0,fun _ => num.widthPositive,fun _ => rfl⟩
  have bigLedger (i : Fin Z.l) : 2*(b*b)≤Z.demandBeforeCycle used i := by
    have before := Z.suffix_demand_measured stub l3 used room i
    have band := (Z.actual_residual_band used l3 room stub i).1
    have need := Rat.mul_le_mul_of_nonneg_left (num.cyclicWidth i) (Rat.le_of_lt bp)
    apply Rat.natCast_le_natCast.mp
    have beq := congrArg (fun x : Nat => (x:Rat)) before
    push_cast at beq ⊢
    have d0 : 0≤(stub.debit i:Rat) := Rat.natCast_nonneg
    change (b:Rat)*(Z.terminalMean i-(δ*Z.terminalMean i+(Z.allowance:Rat)))≤_ at band
    change (b:Rat)*(2*(b:Rat))≤(b:Rat)*(Z.terminalMean i-(δ*Z.terminalMean i+(Z.allowance:Rat))) at need
    grind
  have margin (e : Edge Z.l) (i : Fin Z.l) (ep : endpoint e i) :
      u≤invoice H C b e i ∧ debitInvoice H C (Z.physicalDefect used) e i≤
        b*(invoice H C b e i-u) := by
    by_cases em : e∈H.edges
    · exact available_invoice_margin H C b u Fcap mu num.muBound (fun j => (limits j).1)
        (fun j => (limits j).2) num.initialMargin
        (fun e em => Z.damage_degree_controls used Fcap prior.damageDegree em) em ep
    · -- Outside the pair roster only the conventional half-shares remain.
      have uHalf : u≤b/2 := by
        have h := num.safeCorrection
        have bCast := Rat.natCast_nonneg (a:=b)
        have iu : 2*u≤b := Rat.natCast_le_natCast.mp (by push_cast; grind)
        omega
      have z : debitInvoice H C (Z.physicalDefect used) e i=0 := by unfold debitInvoice; rw [dite_eq_right em]
      constructor
      · unfold invoice
        rw [dite_eq_right em]
        rcases ep with rfl|rfl
        · simp [uHalf]
        · rw [ite_eq_right e.low_ne_high.symm,ite_eq_left rfl]
          omega
      · simp [z]
  have price (e : Edge Z.l) (_ : e∈H.edges) (i : Fin Z.l) :
      debitInvoice H C (Z.physicalDefect used) e i≤b*invoice H C b e i := by
    by_cases ep : endpoint e i
    · exact Nat.le_trans (margin e i ep).2 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · rw [debitInvoice_off H C _ e i ep]
      exact Nat.zero_le _
  obtain ⟨K⟩ := Z.native_mixed_rejoin used (Z.demandBeforeCycle used) u rate C num.widthPositive num.l4
    bigLedger mass margin num.cutRoom (Z.actual_flow_row_error used C l3 room Fcap rate baseError num.widthPositive
      prior.damageDegree price base num.correctionBudget)
  have reserve := Z.native_reserve_room used C K scale accepted thin cheap num.smallWidth num.totalWidth
    num.totalCorrection (fun i => Rat.le_trans (base i).2
      (Rat.add_le_add_left.mpr num.meanTiny))
  have precise (i : Fin Z.l) : (Z.secondTotal used C K i:Rat)≤(13:Rat)/20*Z.terminalMean i := by
    have a := Rat.natCast_le_natCast.mpr (reserve i)
    have s := Rat.natCast_le_natCast.mpr
      (Nat.sub_le (reserveSize (Z.terminalMean i)) Z.allowance)
    have loT := Z.row_mean scale accepted (Z.reg_mem i)
    have t0 : 0≤Z.terminalMean i := by
      change (n:Rat)/2≤Z.terminalMean i at loT
      have n0 := Rat.natCast_nonneg (a:=n)
      grind
    exact Rat.le_trans a (Rat.le_trans s (reserve_size_lower _ t0))
  have rho1 : rho≤1 := by
    have a := num.rhoClean
    have b := num.etaBound
    grind
  obtain ⟨colors,floor,degG,degT,layers,layerFloor⟩ :=
    Z.actual_layer_capacity used C K l3 room rho num.widthPositive num.rhoPositive rho1 num.layersWide
      (fun i => by
        have rho0 := Rat.le_of_lt num.rhoPositive
        have tlo := Z.row_mean scale accepted (Z.reg_mem i)
        have n0 := Rat.natCast_pos.mpr scale.npos
        change (n:Rat)/2≤Z.terminalMean i at tlo
        have y := precise i
        have g : (7:Rat)/20*Z.terminalMean i≤Z.terminalMean i-(Z.secondTotal used C K i:Rat) := by grind
        have mul := Rat.mul_le_mul_of_nonneg_left g rho0
        have foo := num.layerBudget i
        change 0<Z.terminalMean i-(Z.secondTotal used C K i:Rat) ∧
          0≤δ*Z.terminalMean i+(Z.allowance:Rat) ∧ δ*Z.terminalMean i+(Z.allowance:Rat)≤
            rho*(Z.terminalMean i-(Z.secondTotal used C K i:Rat))/16
        refine ⟨by grind,foo.1,?_⟩
        have div := Rat.mul_le_mul_of_nonneg_right mul (show 0≤(1:Rat)/16 by decide +kernel)
        simp only [Rat.div_def, Rat.one_mul] at div
        exact Rat.le_trans foo.2 div)
  have lower {e : Edge Z.l} (em : e∈H.edges) {i : Fin Z.l} (ep : endpoint e i) :
      eta*(b:Rat)≤(K.shares e i:Rat) :=
    corrected_share_lower H C K mu eta num.muBound (fun j => (limits j).1)
      (fun j => (limits j).2) num.finalMargin em ep
  have actualStock : ∀ e∈H.edges,∀ i,endpoint e i→Z.physicalDefect used e≤b*K.shares e i := by
    apply Z.native_stock_cap used C K Fcap prior.damageDegree
    intro e em i ep
    have h := lower em ep
    have d := num.damageTiny
    have l := Rat.mul_pos num.etaPositive bp
    apply Rat.natCast_le_natCast.mp
    change eta*(b:Rat)≤_ at h
    change (Fcap:Rat)≤eps*(eta*(b:Rat)/2) at d
    have s := Rat.mul_le_mul_of_nonneg_right (show eps≤1 by decide +kernel)
      (show 0≤eta*(b:Rat)/2 by grind)
    grind
  obtain ⟨Q⟩ := Z.invoke_terminal used C K l3 room colors floor num.widthPositive reserve degG degT layers
    actualStock (fun i j jm =>
      Z.direct_pair_rate used C K eta Fcap (floor i) num.widthPositive num.etaPositive num.etaBound
        num.tileWide num.cleanWide
        (Rat.le_trans (by
          apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt bp)
          have a := num.rhoClean; grind) (layerFloor i))
        (Rat.le_trans (by
          apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt bp)
          have a := num.rhoDamage; grind) (layerFloor i))
        num.damageTiny prior.damageDegree (fun e em i ep => lower em ep)
        (Z.damage_safe_rate used C K num.safeCorrection prior.damageSafe) jm)
  exact Q.all_regular_graft oldNonregular (split K.cycle l3 room) prior.cycleClear prior.fringeDone
    prior.insideDone prior.priorND prior.priorReal

end BHPT.SmallCore.Regular.Layout
