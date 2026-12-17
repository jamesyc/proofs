module
public import BHPT.SmallCoreExceptionalLightPairBudget

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster

/-- The two directional means are controlled together on the same stopped
physical prefix. The old marks are not replaced by an independent run. -/
theorem light_pair_scale {K occupied oldX nowX nowY auxY : Nat}
    (deep : 100≤K) (toll : 10^50*occupied≤nowY+auxY)
    (xSmall : nowX≤10300*K) (ySmall : nowY≤10300*K) (auxSmall : auxY≤10^33*K) :
    let q := ((333*K/1000:Nat):Rat)
    ((10009*K*occupied:Nat):Rat)/q+
      ((10009*K/10^50:Nat):Rat)*((nowX:Rat)-(oldX:Rat))/q≤(K:Rat) := by
  let qN := 333*K/1000
  have q0 : 0<qN := by unfold qN;omega
  have wide : K≤4*qN := by unfold qN;omega
  have qR : 0<(qN:Rat) := Rat.natCast_pos.mpr q0
  have qInv : 0≤(qN:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr qR)
  let row := 10009*K
  let step := row/10^50
  have stepCap : 10^50*step≤row := by
    rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have room : row*occupied+step*nowX≤K*qN := by
    apply Nat.le_of_mul_le_mul_left (c:=4*10^50) _ (by decide +kernel)
    have first : 10^50*(row*occupied)≤row*((10300+10^33)*K) := by
      simp only [Nat.add_mul]
      calc
        _ = row*(10^50*occupied) := by ac_rfl
        _ ≤ row*(nowY+auxY) := Nat.mul_le_mul_left _ toll
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add ySmall auxSmall)
    have second : 10^50*(step*nowX)≤row*(10300*K) := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul stepCap xSmall
    calc
      _ = 4*(10^50*(row*occupied)+10^50*(step*nowX)) := by rw [Nat.mul_assoc,Nat.mul_add]
      _ ≤ 4*(row*((10300+10^33)*K)+row*(10300*K)) := Nat.mul_le_mul_left _ (Nat.add_le_add first second)
      _ = (4*10009*(10300+10^33+10300))*(K*K) := by
        unfold row
        rw [←Nat.mul_add,←Nat.add_mul]; ac_rfl
      _ ≤ 10^50*(K*K) := Nat.mul_le_mul_right _ (by decide +kernel)
      _ ≤ 10^50*(K*(4*qN)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wide)
      _ = (4*10^50)*(K*qN) := by ac_rfl
  have mono : (step:Rat)*((nowX:Rat)-(oldX:Rat))≤(step:Rat)*(nowX:Rat) :=
    Rat.mul_le_mul_of_nonneg_left (by have h : (0:Rat)≤oldX := Rat.natCast_nonneg;grind)
      Rat.natCast_nonneg
  change ((row*occupied:Nat):Rat)/(qN:Rat)+(step:Rat)*((nowX:Rat)-(oldX:Rat))/(qN:Rat)≤(K:Rat)
  calc
    _ ≤ ((row*occupied:Nat):Rat)/(qN:Rat)+(step:Rat)*(nowX:Rat)/(qN:Rat) :=
      Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right mono qInv)
    _ = ((row*occupied+step*nowX:Nat):Rat)/(qN:Rat) := by
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.div_def,Rat.add_mul]
    _ ≤ ((K*qN:Nat):Rat)/(qN:Rat) :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr room) qInv
    _ = (K:Rat) := by
      rw [Rat.natCast_mul,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel (qN:Rat) (Rat.ne_of_gt qR),Rat.mul_one]

variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} (pairs : HeavyPairBook t (Fin (m+1+p)))

include pairs in
theorem LightRun.pair_entry_small {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (L : Z.LightRun (jobs Z A cols) Q W I S U)
    (x y : Fin (m+1+p)) (apart : x≠y) (yq : y∈Q) (deep : 100≤Q.length)
    (old : ∀ i,∀ u∈(jobs Z A cols i).old,(jobs Z A cols i).seed.image u∈Q→u∈(jobs Z A cols i).originalAux)
    (off : ∀ x∈W,x∉Q)
    (wt : ∀ i∈I,mass (jobs Z A cols i).originalSelected (tipCount (trees i))≤10009*Q.length)
    (min : ∀ i∈I,∀ u∈(jobs Z A cols i).originalSelected++(jobs Z A cols i).originalAux,10^50≤tipCount (trees i) u)
    (loadX : mass U.paidMarks (LightMark.single x)≤10300*Q.length)
    (loadY : mass U.paidMarks (LightMark.single y)≤10300*Q.length)
    (auxCost : mass I (fun i=>original_aux_bill Z (jobs Z A cols i) y)≤10^33*Q.length) :
    rowMass (L.paidEntries Z (jobs Z A cols) Q W)
      (fun e=>e.center (fun v=>(v.map (LightMark.pair x y)).getD 0))≤(Q.length:Rat) := by
  have positive : 0<333*Q.length/1000 := by omega
  have toll := L.occupied_toll Z pairs y yq (10^50) old off min
  have raw := L.pair_entry_budget Z pairs x y yq apart (10^50) (10009*Q.length)
    (by decide +kernel) positive old off wt (fun i im u um=>min i im u (List.mem_append_left _ um))
  apply Rat.le_trans raw
  exact light_pair_scale deep (by omega) loadX loadY auxCost


/-- A clipped paid score can only lower each exact conditional mean.
No eventual concentration or range estimate is needed for this direction. -/
theorem light_pair_normalized {w t K : Nat} {B : Rat}
    (rows : List (Tape.Entry (Option (LightMark t w)) w)) (x y : Fin w)
    (K0 : 0<K)
    (raw : rowMass rows (fun e=>e.center (fun v=>(v.map (LightMark.pair x y)).getD 0))≤(K:Rat)) :
    rowMass rows (fun e=>e.center (readLight K B (LightMark.pair x y)))*(11000*(K:Rat))≤(K:Rat) := by
  let N := 11000*(K:Rat)
  let cost := fun v : Option (LightMark t w)=>(v.map (LightMark.pair x y)).getD 0
  have n0 : 0<N := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr K0)
  have N0 := Rat.le_of_lt n0
  have ach (e : Tape.Entry (Option (LightMark t w)) w) :
      e.center (readLight K B (LightMark.pair x y))≤N⁻¹*e.center (fun v=>(cost v:Rat)) := by
    change (uniform e.positive).average (fun u=>readLight K B (LightMark.pair x y) (e.event u))≤
      N⁻¹*(uniform e.positive).average (fun u=>(cost (e.event u):Rat))
    rw [←BlockEligibility.Weighted.Law.average_scale]
    apply BlockEligibility.Weighted.Law.average_mono
    intro u
    cases seen : e.event u with
    | none => simp [readLight,cost]
    | some value =>
      change min B (charge K (LightMark.pair x y value))≤N⁻¹*((LightMark.pair x y value:Nat):Rat)
      rw [Rat.mul_comm,←Rat.div_def]
      change min B (charge K (LightMark.pair x y value))≤charge K (LightMark.pair x y value)
      rw [Rat.min_def];split <;> grind
  have ordered := rowMass_le rows _ _ (fun e _=>ach e)
  rw [rowMass_scale] at ordered
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ordered N0)
  rw [Rat.mul_comm N⁻¹,←Rat.div_def,Rat.div_mul_cancel (Rat.ne_of_gt n0)]
  exact raw


theorem measured_light_pair_mean
    (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
    (offer : ∀ i J (S : Z.LightWorld (t:=t)),valid (i::J) S→¬S.alert Z Q (10200*Q.length)→
      ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (HeavyDateRoster.jobs Z A cols i) S.history Q W [] wBan,
        ∀ choice : C.Payment,valid J (S.advance Z (HeavyDateRoster.jobs Z A cols) i choice))
    (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    {B : Rat} (B0 : 0≤B) (x y : Fin (m+1+p))
    (tr : List (Fin (m+1+p))) (deep : 100≤Q.length)
    (reached : (Z.light_program (HeavyDateRoster.jobs Z A cols) Q W (10200*Q.length)
      valid offer I S ready).run.Reached tr)
    (raw : ∀ (out : Z.LightOutcome (HeavyDateRoster.jobs Z A cols) Q W (10200*Q.length) valid I S) events,
      (Z.light_program (HeavyDateRoster.jobs Z A cols) Q W (10200*Q.length)
        valid offer I S ready).read tr=some (events,out) →
      rowMass (out.exact.paidEntries Z (HeavyDateRoster.jobs Z A cols) Q W)
        (fun e=>e.center (fun v=>(v.map (LightMark.pair x y)).getD 0))≤(Q.length:Rat)) :
    let T := Z.light_program (HeavyDateRoster.jobs Z A cols) Q W (10200*Q.length) valid offer I S ready
    ((T.score (lightTest Q.length B B0 (LightMark.pair x y) false).val
      (lightTest Q.length B B0 (LightMark.pair x y) false).box).observed tr).2*
      (11000*(Q.length:Rat))≤(Q.length:Rat) := by
  let T := Z.light_program (HeavyDateRoster.jobs Z A cols) Q W (10200*Q.length) valid offer I S ready
  obtain ⟨events,out,pay,_⟩ := T.exact_events tr reached
  obtain ⟨zeros,entry,inactive⟩ := Z.light_program_entered (HeavyDateRoster.jobs Z A cols) Q W
    (10200*Q.length) valid offer I S ready tr events out pay
  let f := fun v : Option (LightMark t (m+1+p)) => ((v.map (LightMark.pair x y)).getD 0:Rat)
  have zero : rowMass zeros (fun e=>e.center f)=0 := by
    apply Eq.trans (b:=rowMass zeros (fun _=>0))
    · apply rowMass_congr
      intro e em
      change (uniform e.positive).average (fun a=>f (e.event a))=0
      rw [←BlockEligibility.Weighted.Law.average_const (uniform e.positive) 0]
      apply BlockEligibility.Weighted.Law.average_eq
      intro a
      rw [inactive e em a]
      rfl
    · rw [rowMass_const,Rat.zero_mul]
  have cap : rowMass (T.entries tr) (fun e=>e.center f)≤(Q.length:Rat) := by
    rw [entry]
    unfold rowMass at zero ⊢
    rw [List.map_append,List.sum_append,zero,Rat.add_zero]
    exact raw out events pay
  change ((T.score _ _).observed tr).2*_≤_
  rw [T.entry_means _ _ tr reached]
  exact light_pair_normalized _ x y (by omega) cap

end BHPT.SmallCore.Regular.Layout
