module
public import BHPT.SmallCoreHeavyReady
public import BHPT.SmallCoreHeavySeedMass

@[expose] public section

/-! The concentrated prepayment band is a physical conservation law:
the original seed, bad tips, and good tips exhaust the final tape. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
open DiffuseOwner DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat}

namespace Phases
variable {A : Source F T R} (P : Phases A)

theorem physical_host_bills {E : Ledger F 4} {xs : List (Fin b)}
    (h : FullCore E.block) (tr : Trace A.layout .directed A.start P.all xs E) (x : Fin b) :
    (MultiLeaf.copies h.frames).rightDegree x=
      mass (current A.seed) (atHost A.seed x)+E.usage 2 x+E.usage 3 x := by
  have seed := current_roster A.seed
  have roster := seed.extend (S:=A.start) tr
  rw [host_stock h x roster]
  have append (L M : List (Site F)) (S : State F) :
      mass (L++M) (atHost S x)=mass L (atHost S x)+mass M (atHost S x) := by
    simp only [mass,List.map_append,List.sum_append]
  rw [append,host_mass_preserved x seed tr.keeps_original,
    native_trace_actual_charge tr 2 x,native_trace_actual_charge tr 3 x]
  have charge :
      mass (P.all.map PrefixBills.id) (atHost E.block x)=
      mass P.all (fun s => if (E.block.placement s.read.guest).image s.original=x then s.increment 2 else 0)+
      mass P.all (fun s => if (E.block.placement s.read.guest).image s.original=x then s.increment 3 else 0) := by
    rw [←mass_add]
    unfold mass
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s sm
    obtain ⟨tag,i,u,_,rfl⟩ := P.genuine _ sm
    let y := (E.block.placement i).image u
    change (if y=x then tipCount (F i) u else 0)=
      (if y=x then (if A.ok i u then 0 else tipCount (F i) u) else 0)+
      (if y=x then A.goodTips i u else 0)
    unfold Source.goodTips
    cases A.ok i u <;> by_cases h : y=x <;> simp [h]
  change _=mass (current A.seed) (atHost A.seed x)+(0+_)+(0+_)
  rw [charge,Nat.zero_add,Nat.zero_add,Nat.add_assoc]

end Phases
namespace Source
variable (A : Source F T R)

theorem bad_tips_small {B : LoadCaps.Bank 4 b} (caps : A.Caps B) (x : Fin b) :
    (B 2 x:Rat)≤3*precision R*exactMean F := by
  have r0 : (0:Rat)<(R:Rat) := Rat.natCast_pos.mpr A.r0
  have r3 : (10000000:Rat)≤(R:Rat)^3 := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr
      (Nat.le_trans (by decide : 10000000≤1000000^3) (Nat.pow_le_pow_left A.big _))
  have r4 : (R:Rat)^4=(R:Rat)^3*(R:Rat) := by rw [Rat.pow_succ]
  have div := Rat.mul_le_mul_of_nonneg_right r3 (Rat.le_of_lt A.t0)
  have flat : 10000000*exactMean F/(R:Rat)^4≤precision R*exactMean F := by
    apply div_le_from_mul (Rat.pow_pos r0)
    unfold precision
    rw [r4]
    have c := Rat.inv_mul_cancel _ (Rat.ne_of_gt r0)
    grind only [Rat.mul_assoc,Rat.mul_comm]
  have d := (caps x).2.2
  grind

end Source

private theorem same_total (G : BipartiteCopies b b k) :
    rowMass (List.finRange b) (fun i => (G.leftDegree i:Rat))=
      rowMass (List.finRange b) (fun x => (G.rightDegree x:Rat)) := by
  rw [rowMass_nat,rowMass_nat]
  unfold BipartiteCopies.leftDegree BipartiteCopies.rightDegree
  rw [mass_bucket _ (List.nodup_finRange _),mass_bucket _ (List.nodup_finRange _)]
  simp [List.mem_finRange]

/-- A physical two-sided band follows from the guest band and
within-host oscillation. No centering of the greedy stock is assumed. -/
theorem DegreeBand.of_left_and_spread (G : BipartiteCopies b b k) (b0 : 0<b)
    (t e s : Rat)
    (left : ∀ i,t-e≤(G.leftDegree i:Rat) ∧ (G.leftDegree i:Rat)≤t+e)
    (spread : ∀ x y,(G.rightDegree x:Rat)≤(G.rightDegree y:Rat)+s) :
    G.DegreeBand t (e+s) := by
  have r := Rat.natCast_pos.mpr b0
  have ss : 0≤s := by have h := spread ⟨0,b0⟩ ⟨0,b0⟩; grind
  constructor
  · intro i
    have h := left i
    constructor <;> grind
  · intro x
    have lo := rowMass_le (List.finRange b) _ _ (fun y _ => (left y).1)
    have hi := rowMass_le (List.finRange b) _ _ (fun y _ => (left y).2)
    rw [rowMass_const,List.length_finRange,same_total G] at lo
    rw [rowMass_const,List.length_finRange,same_total G] at hi
    have upper := rowMass_le (List.finRange b)
      (fun y => (G.rightDegree y:Rat)) (fun _ => (G.rightDegree x:Rat)+s)
      (fun y _ => spread y x)
    have lower := rowMass_le (List.finRange b)
      (fun _ => (G.rightDegree x:Rat)-s) (fun y => (G.rightDegree y:Rat))
      (fun y _ => by have z := spread x y; grind)
    rw [rowMass_const,List.length_finRange] at upper lower
    have u := Rat.le_of_mul_le_mul_right (Rat.le_trans lo upper) r
    have l := Rat.le_of_mul_le_mul_right (Rat.le_trans lower hi) r
    constructor <;> grind

namespace ClassData
variable {n Q r : Nat} {δ : Rat}
variable (D : ClassData F n R r) (p : BlockParameters b n Q T R δ)
variable (size : 2^r≤b) (cores : ∀ i,(F i).coreCount≤T)

theorem prepayment_band
    (P : Phases (D.toSource p size cores))
    {E : Ledger F 4} {xs : List (Fin b)}
    (h : FullCore E.block)
    (tr : Trace (D.toSource p size cores).layout .directed (D.toSource p size cores).start P.all xs E)
    (caps : (D.toSource p size cores).Caps E.usage)
    (gap : ∀ x y,(E.usage 3 x:Rat)≤(E.usage 3 y:Rat)+10*precision R*exactMean F) :
    (MultiLeaf.copies h.frames).DegreeBand (exactMean F) (δ*exactMean F-(b:Rat)) := by
  let A := D.toSource p size cores
  let G := MultiLeaf.copies h.frames
  let t := exactMean F
  let ρ := precision R
  have n4 := p.bounds.2.2.2.2
  have n0 : 0<n := by omega
  have t0 : 0≤t := Rat.le_of_lt A.t0
  have w0 : 0<ρ*(n:Rat) := Rat.mul_pos A.p0 (Rat.natCast_pos.mpr n0)
  have left := h.guest_band n T ρ A.b0 w0 D.sizeKey D.sameSize cores
  have mean := D.mean_lower A.b0
  have scale := Rat.mul_le_mul_of_nonneg_right p.scale t0
  have tl : (T:Rat)≤(b:Rat) := Rat.natCast_le_natCast.mpr p.bounds.1
  have sh := p.short
  have norm := Rat.mul_le_mul_of_nonneg_left mean (Rat.le_of_lt A.p0)
  have u := theta_le_rho p
  have seedPay := Rat.mul_le_mul_of_nonneg_right u (Rat.natCast_nonneg (a:=n))
  have bbad (x : Fin b) : (E.usage 2 x:Rat)≤3*ρ*t := A.bad_tips_small caps x
  have spread (x y : Fin b) : (G.rightDegree x:Rat)≤(G.rightDegree y:Rat)+21*ρ*t := by
    have seed := (D.seed_host_spread size A.r0 n0 n4 x x y).1
    have good := gap x y
    have bad := bbad x
    have nonneg := Rat.natCast_nonneg (a:=E.usage 2 y)
    have xx := congrArg (fun m : Nat => (m:Rat)) (P.physical_host_bills h tr x)
    have yy := congrArg (fun m : Nat => (m:Rat)) (P.physical_host_bills h tr y)
    push_cast at xx yy
    change (G.rightDegree x:Rat)=_ at xx
    change (G.rightDegree y:Rat)=_ at yy
    change (G.rightDegree x:Rat)=(mass (current (D.initial size)) (atHost (D.initial size) x):Rat)+_+_ at xx
    change (G.rightDegree y:Rat)=(mass (current (D.initial size)) (atHost (D.initial size) y):Rat)+_+_ at yy
    grind
  have core := DegreeBand.of_left_and_spread G A.b0 t (ρ*(n:Rat)+(T:Rat)) (21*ρ*t) left spread
  have slack : ρ*(n:Rat)+(T:Rat)+21*ρ*t≤δ*t-(b:Rat) := by
    change (300000*ρ)*t≤δ*t at scale
    grind
  constructor
  · intro i
    have bnd := core.1 i
    constructor <;> grind
  · intro x
    have bnd := core.2 x
    constructor <;> grind

end ClassData
end BHPT.SmallCore.Heavy
