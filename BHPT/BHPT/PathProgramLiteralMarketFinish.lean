module
public import BHPT.PathProgramActualLaunchReads
public import BHPT.PathProgramLaunchRoads
public import BHPT.PathProgramLaunchPinLedger
public import BHPT.PathProgramSevenInventory
public import BHPT.PathCOddHallSchedule
public import BHPT.PathDRawAligned
public import BHPT.PathPCanonicalFinish

@[expose] public section

/-! The paper's finite C–G decoder consumes the real B market and the
measured endpoint book on the same original placement, not a promise
of independent conditional C statistics. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge Coins Nibble RawThin Engine
variable {g n c h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c (pathSeed c) h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "V" => (N:Rat)
local notation "Label" => Fin (hostOrder n)

private theorem market_max_left (a b : Rat) : a≤max a b := by
  rw [Rat.max_def];split <;> grind only

private theorem market_max_right (a b : Rat) : b≤max a b := by
  rw [Rat.max_def];split <;> grind only


private theorem pre_c_long_match (J : Exterior A.C n) :
    preCLongPairs J A.fOwner =
      ((realAddresses A.C).filter (fun a=>decide (a.1∈A.rows.second))).map (endsAt J) := by
  unfold preCLongPairs
  congr 1
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq]
  have own : (∃ i,A.fOwner i=a.1) ↔ a.1∈A.rows.second := by
    rw [←A.fOwner_list,List.mem_map]
    simp only [List.mem_finRange,true_and]
  exact ⟨fun h=>own.mp h.2,fun h=>⟨by
    unfold lengthAt
    rw [(A.counts a.1).2 a.2,(A.rows.in_second h).2]
    rfl,own.mpr h⟩⟩

set_option maxHeartbeats 12000000 in
theorem finish_from_actual_market {I J : Exterior A.C n} (same : J.image=I.image)
    (o : Label) (raw : Fin g→Label→Bool)
    {ξ e : Rat} {rate : Fin g→Rat}
    (M : RawThin.BMarket J.residual raw A.rows.first A.rows.second A.rows.third (pathRatio U n) rate ξ)
    (E : EndpointReads A J raw (pathRatio U n) e)
    (eq : ∀ i,rate i=(A.quota i:Rat)/V)
    (seat : ∀ i,baseSeat U≤rate i) (budget : BudgetB J)
    (closed : ∀ i x,¬(A.C i).cutInterior x→raw i (J.image i x)=false)
    (rows : g≤2*N) (c0 : 0<c)
    (cap : ∀ x y : Label,x≠y→(tickets A.C).countP (actualPairHit I x y)≤fourthUp N+11)
    (oddCap : 33^4≤N) (oddLen : (400*(2*U.f))^2≤N)
    (roadSize : (400*pathRoadDen U)^2≤N) (roadFee : ξ≤pathRoadFloor U*V)
    (hallSize : U.hallSize≤N) (hallFee : max ξ e≤U.hallTick*V)
    (p2 : U.p2LiteralCutoff≤n)
    (rawFee : max (ξ+1) e + 100≤U.rawCTick*V) :
    Nonempty (PaidCrops J) := by
  let r := fourthUp N+11
  let Emax := max ξ e
  let ν := max (ξ+1) e
  have r0 : 1≤r := by unfold r;omega
  have dEQ : pathRatio U n=U.physicalDensity n := rfl
  have density := (path_rates U c0 A.big).1
  have freeEq : baseSeat U=U.freeFloor := by
    unfold baseSeat Orders.freeFloor
    rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.one_mul]
  have fMode : ∀ i∈A.rows.third,rate i=U.sevenFree n := by
    intro i mi
    rw [eq,A.quota_third mi]
    rfl
  have m := M.weaken (market_max_left ξ e)
  have m' : RawThin.BMarket J.residual raw A.rows.first A.rows.second A.rows.third (U.physicalDensity n) rate Emax := dEQ ▸ m
  have massEq : (((2*U.rows n*U.middle n+2*U.long n*U.long n+2*U.rows n*U.short n:Nat):Rat)/V) =
      2*((U.short n*U.rows n+U.middle n*U.rows n+U.long n*U.long n:Nat):Rat)/V := by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind only
  have anch := (E.anchors o).grow (market_max_right ξ e)
  rw [massEq] at anch
  obtain ⟨hall,select⟩ := U.paid_odd_by_clock A.big hallSize budget A.thirdUnique A.third
    (fun i=>freeEq ▸ seat i)
    (Rat.le_trans (U.beforeFree_lower A.big) (U.sevenFree_unit A.big).1)
    (U.sevenFree_unit A.big).2 fMode hallFee m' anch
  have road := A.launch_road_from_market M density seat roadFee
  let crop := A.odd_crop_from_paid same hall select closed cap oddCap oddLen
    (Nat.succ_pos _) roadSize (fun i X nd len _=>road i X nd len)
  have f2 : 2≤U.long n := by
    have b : 2*U.f≤n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) A.big)
    unfold Orders.long
    exact (Nat.le_div_iff_mul_le U.positive.2.2.2).mpr (Nat.le_trans b (by unfold hostOrder;omega))
  let Stage := A.launch_from_inventory J o raw hall crop rows f2
  have capJ : ∀ x y : Label,x≠y→(tickets A.C).countP (actualPairHit J x y)≤r := by
    intro x y ne
    have test : actualPairHit J x y=actualPairHit I x y := by
      funext a
      simp only [actualPairHit,endsAt,startAt,stopAt,same]
    rw [test]
    exact cap x y ne
  have p := A.true_launch_reads M E eq (crop_hit_to_seven J r capJ) o
    (market_max_left _ _) (Rat.le_trans (by grind only : ξ≤ξ+1) (market_max_left _ _)) (market_max_right _ _)
  have uF : U.freeFloor≤j1Seat U n := by
    let i := A.fOwner ⟨0,by omega⟩
    have q := seat i
    rw [freeEq,eq,A.quota_second (A.fOwner_mem _)] at q
    exact q
  let gamma := (((2*U.rows n*U.short n:Nat):Rat)/V)
  have Yeq : (j2Seat U n)^2*(U.short n:Rat)=(U.canonicalGuest n).Y := by
    change (j2Seat U n)^2*(U.short n:Rat)=(U.short n:Rat)*(j2Seat U n)^2
    exact Rat.mul_comm ..
  have Zeq : gamma*j2Seat U n=(U.canonicalGuest n).Z := by
    unfold gamma Orders.canonicalGuest
    change (((2*U.rows n*U.short n:Nat):Rat)/V)*j2Seat U n=
      (2*((U.short n*U.rows n:Nat):Rat)/V)*j2Seat U n
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  rw [dEQ,Yeq,Zeq] at p
  have t0 := U.rawCTick_pos
  have qFee : ν≤40*U.rawCTick*V := by
    have h:=Rat.mul_nonneg (Rat.le_of_lt t0) (Rat.natCast_nonneg (a:=N))
    grind only
  have enlarged : LaunchReads J o raw A.fOwner A.endpointJ2 (U.rows n) (40*U.rawCTick*V)
    (U.physicalDensity n) (U.sevenFree n) (j1Seat U n) gamma (U.canonicalGuest n).Y (U.canonicalGuest n).Z r := by
    obtain ⟨graph,sh,size,free,ends,adj,anchor,sct,long⟩ := p
    refine ⟨⟨graph.unit,fun X nd len away=>(graph.count X nd len away).grow qFee⟩,
      fun i hi=>⟨(sh i hi).unit,fun X nd len away=>((sh i hi).count X nd len away).grow qFee⟩,
      size,fun x y a b c=>(free x y a b c).grow qFee,fun x y a b c=>(ends x y a b c).grow qFee,
      fun i x a b c=>(adj i x a b c).grow qFee,fun x a=>(anchor x a).grow qFee,sct,?_⟩
    exact ⟨fun i=>⟨(long.row i).unit,fun X nd len away=>((long.row i).count X nd len away).grow qFee⟩,
      fun x y a b c=>(long.pair x y a b c).grow qFee⟩
  have D := A.true_raw_d_tests M E eq o (market_max_left _ _)
    (Rat.le_trans (by grind only : ξ≤ξ+1) (market_max_left _ _)) (market_max_right _ _)
  have D' : RawDTests (oddPalette o) o J.residual (fun i=>raw (A.dOwner i)) (preCArmPins J A.dOwner)
      (U.rows n) (U.originalArmFree n) (U.physicalDensity n) ν (U.originalArmPins n) := by
    have a : (((2*U.rows n*U.middle n:Nat):Rat)/V)=U.originalArmPins n := by
      unfold Orders.originalArmPins ratio
      rw [Nat.mul_right_comm]
    rw [a,dEQ] at D
    exact D.read_same_pins (fun i=>(named_original_row_pins (I:=J) (A.dOwner i)).symm)
  have planD := U.recenter_raw_arm A.big (by rw [oddPalette_len];unfold hostOrder;omega) D'
  have LC : e≤4*U.rawCTick*V := by
    have h := Rat.mul_nonneg (Rat.le_of_lt t0) (Rat.natCast_nonneg (a:=N))
    have q := market_max_right (ξ+1) e
    grind only
  have long (x : Label) : Near (endIncidence x (preCLongPairs J A.fOwner):Rat)
      (2*ratio (U.long n*U.long n) (hostOrder n)) e := by
    rw [A.pre_c_long_match J]
    have h := E.j1Anchor x
    unfold ratio
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
    have id : 2*((U.long n:Rat)*(U.long n:Rat))/V=
      2*((U.long n:Rat)*(U.long n:Rat)/V) := by simp only [Rat.div_def,Rat.mul_assoc]
    rw [Rat.natCast_mul,←id,←Rat.mul_assoc]
    exact h
  exact paid_from_literal_B p2 Stage A.total_original_sevens r0 (Nat.le_refl r)
    (fun x y _ _ _=>by
      have k := all_ticket_pairs_paid same x y cap
      change ((realAddresses A.C).map (endsAt J)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤r
      have q : OddActual.allEnds J=(realAddresses A.C).map (endsAt J) := OddActual.all_ends_eq J
      rwa [q,show (fun (e : Label×Label)=>decide ((e.1=x ∧ e.2=y) ∨ (e.2=x ∧ e.1=y)))=
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x))) by
          funext e; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; grind only] at k)
    (fun i hi=>A.original_seven_inventory (of_decide_eq_true hi)) rawFee LC uF enlarged planD (fun x _=>long x)

end BHPT.AtomPrep.Parity.PathOpening
