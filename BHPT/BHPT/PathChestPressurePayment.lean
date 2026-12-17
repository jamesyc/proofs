module
public import BHPT.PathChestPressureRepair

@[expose] public section

/-! Genuine exact quota repair on a side tape with the measured
pressure properties. Parity is checked before the draw. No per-guest
spread assumption on the chosen flips is needed for these observables. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {d U V fm fp ε : Rat} (ω : SideBit t → Bool)

theorem sample_parity :
    ((sampleTape E ω).total false + (sampleTape E ω).total true)%2 =
      (E.debit false + E.debit true)%2 := by
  have local_rule (i : Fin t) :
      (((sampleTape E ω).word i).diag false + ((sampleTape E ω).word i).diag true)%2 =
        ((E.word i).diag false + (E.word i).diag true)%2 := by
    have g := cross_parity ((sampleTape E ω).word i)
    have w := cross_parity (E.word i)
    have a0 : ((sampleTape E ω).word i).a0=(E.word i).a0 := E.startSide i
    have a7 : ((sampleTape E ω).word i).a7=(E.word i).a7 := E.stopSide i
    rw [a0,a7] at g
    omega
  unfold SwitchTape.total EBook.debit
  generalize List.finRange t=L
  induction L with
  | nil => rfl
  | cons x L ih =>
    have q := local_rule x
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem integer_distance {x y : Int} {h : Rat} {r : Nat}
    (z : Near (x:Rat) (y:Rat) h) (budget : h + 1 ≤ (r:Rat)) : (y-x).natAbs+1 ≤ r := by
  have h1 : y-x+1≤(r:Int) := by
    have d := z.down
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast]
    grind only
  have h2 : x-y+1≤(r:Int) := by
    have d := z.up
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast]
    grind only
  omega

theorem pay_sensor_quotas {r : Nat} {p h : Rat}
    (obs : RawPressure E d fm fp p h (sampleTape E ω))
    (D : Bool → Int) (exactMean : ∀ s,expectedQuota E fm fp s=(D s:Rat))
    (parity : (D false + D true)%2=(E.debit false + E.debit true)%2)
    (budget : h+1 ≤ (r:Rat)) (supply : (r:Rat)+h < (t:Rat)/10) :
    Nonempty ((sampleTape E ω).Repair (D false-(sampleTape E ω).total false)
      (D true-(sampleTape E ω).total true) r (r+1)) := by
  let T := sampleTape E ω
  have dist (s : Bool) : (D s-T.total s).natAbs+1 ≤ r := by
    have h := obs.diag s
    rw [exactMean] at h
    exact integer_distance h budget
  have a := dist false
  have z := dist true
  have par := sample_parity E ω
  change (T.total false + T.total true)%2=_ at par
  apply T.repair_exact (D false-T.total false) (D true-T.total true) r (r+1) t 0
  · omega
  · unfold EFlip.potential; split <;> omega
  · omega
  · intro i
    simpa only [SwitchTape.guestStock,List.length_finRange] using
      List.length_filter_le (fun a => T.guest a == i) (List.finRange t)
  · intro k
    have s : (t:Rat)/10≤((T.buckets k).length:Rat) + h := obs.buckets k
    rw [Nat.zero_mul,Nat.add_zero]
    apply Rat.natCast_lt_natCast.mp
    grind only

variable {a c : Int} {r k : Nat}
def writeTape (R : (sampleTape E ω).Repair a c r k) : EBook I G t where
  sub := E.sub
  origin := E.origin
  unique := E.unique
  seven := E.seven
  free := E.free
  oldForbidden := E.oldForbidden
  side := E.side
  word := ((sampleTape E ω).repaired R).word
  startSide i := congrArg Prod.fst ((sampleTape E ω).same_left R i).symm
  stopSide i := congrArg Prod.fst ((sampleTape E ω).same_right R i).symm

theorem write_debit (D : Bool → Int) (R : (sampleTape E ω).Repair
    (D false-(sampleTape E ω).total false) (D true-(sampleTape E ω).total true) r k)
    (s : Bool) : (writeTape E ω R).debit s=D s := by
  change ((sampleTape E ω).repaired R).total s=_
  rw [SwitchTape.total_repaired]
  cases s
  · rw [R.left]; omega
  · rw [R.right]; omega

end BHPT.PathCase.StageG
