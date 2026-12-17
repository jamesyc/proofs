module
public import BHPT.SmallCoreHeavyBills

@[expose] public section

/-! A single stock for old and new native placements. Bad steps check
*all* prior degree and future-child charges. Subsequent good steps see
no load guard besides the least-price comparison. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
namespace Source
variable (A : Source F T R)

private theorem lower_floor (c : Rat) (p : 0≤c) :
    (floorCap c:Rat)≤c ∧ c<(floorCap c:Rat)+1 := by
  have f0 : 0≤c.floor := Rat.le_floor_iff.mpr (by simpa using p)
  unfold floorCap
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  refine ⟨Rat.floor_le c,?_⟩
  have f := Rat.lt_floor_add_one c
  rw [Rat.intCast_add] at f
  exact f

private theorem floor_loss (B : Bank 4 b) (j : Fin 4) (c bound : Rat)
    (p : 0<c) (cost : (total B j:Rat)≤bound*c) :
    ((overloaded B j (floorCap c)).length:Rat)≤bound := by
  let z := (overloaded B j (floorCap c)).length
  have h := (Nat.le_div_iff_mul_le (by omega : 0<floorCap c+1)).mp (overload_count B j (floorCap c))
  have e := Rat.natCast_le_natCast.mpr h
  push_cast at e
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (lower_floor _ (Rat.le_of_lt p)).2)
    (Rat.natCast_nonneg (a:=z))
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans q (Rat.le_trans e cost)) p

theorem small_overloads {L : List (Task F 1 4)} {X : Ledger F 4} {xs : List (Fin b)}
    (P : Phases A) (tr : Trace A.layout .directed A.start L xs X) (sub : L⊆P.all)
    (tag : Bool) (early : tag=true→L⊆P.stream true) (i : Fin b) (u : Fin (F i).order) :
    let s := A.task tag i u
    ((LoadCaps.guard X.usage s.active s.cap).length:Rat)≤(1:Rat)/250*1*(b:Rat) := by
  obtain ⟨D,C,W⟩ := P.all_bills tr sub
  have t := A.t0
  have b0 : (0:Rat)≤(b:Rat) := Rat.natCast_nonneg
  have d : ((overloaded X.usage 0 (10000000*T)).length:Rat)≤(b:Rat)/1000000 := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0<10000000*T+1)).mp
      (overload_count X.usage 0 (10000000*T))
    have z := Rat.natCast_le_natCast.mpr (Nat.le_trans h D)
    push_cast at z
    have p : 0≤((overloaded X.usage 0 (10000000*T)).length:Rat) := Rat.natCast_nonneg
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr A.T0)
    have y := Rat.mul_nonneg b0 (Rat.natCast_nonneg (a:=T))
    grind
  have ct : 0<10000000*exactMean F := Rat.mul_pos (by decide +kernel) t
  have room := Rat.mul_nonneg b0 (Rat.le_of_lt t)
  have child : ((overloaded X.usage 1 (floorCap (10000000*exactMean F))).length:Rat)≤
      (b:Rat)/1000000 := by
    apply floor_loss X.usage 1 _ _ ct
    grind
  have r4 : 0<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr A.r0)
  have tips : ((overloaded X.usage 2 (floorCap (10000000*exactMean F/(R:Rat)^4))).length:Rat)≤
      (b:Rat)/1000000 := by
    apply floor_loss X.usage 2 _ _ (Rat.mul_pos ct (Rat.inv_pos.mpr r4))
    apply Rat.le_trans W
    apply Rat.le_of_mul_le_mul_right _ r4
    rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt r4),
      Rat.mul_assoc,Rat.mul_assoc _ ((R:Rat)^4)⁻¹,Rat.inv_mul_cancel _ (Rat.ne_of_gt r4),Rat.mul_one]
    grind
  dsimp only
  cases pass : A.ok i u
  · simp only [task,pass,Bool.false_eq_true,↓reduceIte,LoadCaps.guard,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_append,Rat.natCast_add,
      show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide]
    grind
  · cases tag
    · simp [task,pass,LoadCaps.guard]; grind
    · have g := P.sample_bills tr (early rfl)
      have cap : ((overloaded X.usage 3 (floorCap (exactMean F/100))).length:Rat)≤
          (1:Rat)/250*1*(b:Rat) := by
        apply floor_loss X.usage 3 _ _ (Rat.mul_pos t (Rat.inv_pos.mpr (by decide +kernel)))
        have h := Rat.mul_le_mul_of_nonneg_right A.small room
        unfold sampleAlpha at *
        grind
      simpa [task,pass,LoadCaps.guard] using cap

def Caps (_A : Source F T R) (B : Bank 4 b) : Prop :=
  ∀ x,(B 0 x:Rat)≤10000001*(T:Rat)+(R:Rat)^4*(T:Rat)/exactMean F*(B 3 x:Rat) ∧
    (B 1 x:Rat)≤10000002*exactMean F+(R:Rat)^4*(B 3 x:Rat) ∧
    (B 2 x:Rat)≤10000000*exactMean F/(R:Rat)^4+2*precision R*exactMean F

theorem start_caps : A.Caps A.start.usage := by
  intro x
  have t0 := Rat.le_of_lt A.t0
  have d := Rat.mul_nonneg (show (0:Rat)≤10000001 by decide +kernel) (Rat.natCast_nonneg (a:=T))
  have p := Rat.mul_nonneg (show (0:Rat)≤10000002 by decide +kernel) t0
  have r4 : 0<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr A.r0)
  have w := Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤10000000 by decide +kernel) t0)
    (Rat.le_of_lt (Rat.inv_pos.mpr r4)))
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (show (0:Rat)<2 by decide) A.p0) A.t0))
  simp only [start,Rat.natCast_ofNat,Rat.mul_zero,Rat.add_zero]
  exact ⟨d,p,w⟩

theorem caps_update (B : Bank 4 b) (old : A.Caps B)
    (tag : Bool) (i : Fin b) (u : Fin (F i).order) (um : u∈A.unplaced i)
    (a : Fin b) (allowed : a∉LoadCaps.guard B (A.task tag i u).active (A.task tag i u).cap) :
    A.Caps (updated B a (A.task tag i u).increment) := by
  intro x
  by_cases h : x=a
  · subst x
    obtain ⟨d,c,w⟩ := old a
    have t := A.t0
    have r4 : 0<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr A.r0)
    have tp := Rat.natCast_pos.mpr A.T0
    have initial (j : Fin 4) (jm : j∈(A.task tag i u).active) :
        B j a≤(A.task tag i u).cap j :=
      Nat.le_of_not_gt (fun g => allowed ((guard_iff _ _ _ _).mpr ⟨j,jm,g⟩))
    simp only [selected_increment,Rat.natCast_add]
    have d0 : (A.task tag i u).increment 0=(F i).coreGraph.degree u := rfl
    have c0 : (A.task tag i u).increment 1=A.later i u := rfl
    have w0 : (A.task tag i u).increment 2=(if A.ok i u then 0 else tipCount (F i) u) := rfl
    have g0 : (A.task tag i u).increment 3=(if A.ok i u then tipCount (F i) u else 0) := rfl
    rw [d0,c0,w0,g0]
    cases pass : A.ok i u
    · simp only [Bool.false_eq_true,↓reduceIte,Rat.natCast_ofNat,Rat.add_zero]
      have deg := Rat.natCast_le_natCast.mpr (A.degree_bound i u)
      have ch := A.later_bound i u
      have ti := A.small_site i u um
      have pre := Rat.natCast_le_natCast.mpr
        (show B 0 a≤10000000*T from initial 0 (by simp [task,pass]))
      push_cast at pre
      have ct : 0≤10000000*exactMean F := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt t)
      have cc := Rat.le_trans (Rat.natCast_le_natCast.mpr
        (show B 1 a≤floorCap (10000000*exactMean F) from initial 1 (by simp [task,pass])))
        (lower_floor _ ct).1
      have ww := Rat.le_trans (Rat.natCast_le_natCast.mpr
        (show B 2 a≤floorCap (10000000*exactMean F/(R:Rat)^4) from initial 2 (by simp [task,pass])))
        (lower_floor _ (Rat.mul_nonneg ct (Rat.le_of_lt (Rat.inv_pos.mpr r4)))).1
      have rg := Rat.mul_nonneg (Rat.le_of_lt r4) (Rat.natCast_nonneg (a:=B 3 a))
      have dg := Rat.mul_nonneg
        (Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos r4 tp)) (Rat.le_of_lt (Rat.inv_pos.mpr t)))
        (Rat.natCast_nonneg (a:=B 3 a))
      grind
    · simp only [↓reduceIte,Rat.natCast_ofNat,Rat.add_zero]
      have hc : (A.later i u:Rat)≤(R:Rat)^4*(tipCount (F i) u:Rat) := by
        rw [A.later_cast]
        exact (of_decide_eq_true pass).2
      have q := (of_decide_eq_true pass).1
      have scale := Rat.mul_le_mul_of_nonneg_right q
        (Rat.mul_nonneg (Rat.le_of_lt tp) (Rat.le_of_lt (Rat.inv_pos.mpr t)))
      have one : (exactMean F/(T:Rat))*((T:Rat)/exactMean F)=1 := by
        rw [Rat.div_def (T:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt tp),
          Rat.mul_inv_cancel _ (Rat.ne_of_gt t)]
      have v := congrArg (fun z : Rat => z*((F i).coreGraph.degree u:Rat)) one
      simp only [Rat.div_def] at scale v d ⊢
      grind
  · simpa [updated,h] using old x

end Source
end BHPT.SmallCore.Heavy
