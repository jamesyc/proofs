module
public import BHPT.SmallCoreGreedyMaskedBounds

@[expose] public section

/-! A one-cell version of the deterministic estimate. A zero-weight
move may be a placeholder for an interleaved task of another type.
Only positive moves must have a large menu. -/
namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}
def positive (e : Move q) : Bool := decide (0<e.weight)

theorem Legal.eraseZeros {S : Fin q→Nat} {L : List (Move q)} (law : Legal S L) :
    Legal S (L.filter positive) ∧ final S (L.filter positive)=final S L ∧
      weight (L.filter positive)=weight L := by
  induction law with
  | done => exact ⟨.done _,rfl,rfl⟩
  | step S e L here least proof ih =>
    obtain ⟨ok,see,sum⟩ := ih
    rw [List.filter_cons]
    by_cases good : positive e=true
    · rw [ite_eq_left good]
      exact ⟨.step _ _ _ here least ok,see,congrArg (fun z => e.weight+z) sum⟩
    · rw [ite_eq_right good]
      have eq : e.weight=0 := by simp [positive] at good; omega
      have same : update S e=S := by funext x; simp [update,eq]
      rw [same] at ok see
      refine ⟨ok,?_,?_⟩
      · change _=final (update S e) L
        rwa [same]
      · change _=e.weight+weight L
        rwa [eq,Nat.zero_add]

theorem covered_paid {S : Fin q→Nat} (T : List (Move q)) (test : Move q→Bool) (x : Fin q) :
    S x+covered T test x≤final S T x := by
  induction T generalizing S with
  | nil => exact Nat.le_refl _
  | cons e L ih =>
    have old := ih (S:=update S e)
    rw [covered_cons]
    change _≤final (update S e) L x
    have ef : (if test e=true ∧ e.host=x then e.weight else 0)≤
        (if x=e.host then e.weight else 0) := by
      split
      · rename_i z; rw [ite_eq_left z.2.symm]; exact Nat.le_refl _
      · exact Nat.zero_le _
    unfold update at old ⊢
    omega

def witnessDensity (precision : Rat) : Rat := precision/100000000
variable {precision : Rat}

theorem witnesses_large {P T : List (Move q)} (t : Rat) (t0 : 0<t)
    (cap : ∀ y,(final (fun _ => 0) (P++T) y:Rat)≤25000*t)
    (x : Fin q)
    (p0 : 0≤precision) (paid : precision/3000*(q:Rat)*t≤(weight (T.filter (allowedAt x)):Rat)) :
    witnessDensity precision*(q:Rat)≤((terminalWitnesses T x).length:Rat) := by

  let M := (25000*t).floor.toNat
  have each (y : Fin q) : covered T (allowedAt x) y≤M := by
    have part := covered_paid (S:=final (fun _ => 0) P) T (allowedAt x) y
    rw [←final_append] at part
    have le : (final (fun _ => 0) (P++T) y:Int)≤(25000*t).floor :=
      Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact cap y)
    unfold M
    omega
  have price : (M:Rat)≤25000*t := by
    have nonneg : 0≤(25000*t).floor := Rat.le_floor_iff.mpr (by
      simpa using Rat.mul_nonneg (show (0:Rat)≤25000 by decide +kernel) (Rat.le_of_lt t0))
    unfold M
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg nonneg]
    exact Rat.floor_le _
  have upper := Rat.natCast_le_natCast.mpr (charge_witness_bound T x M each)
  rw [Rat.natCast_mul] at upper
  have sizes := Rat.mul_le_mul_of_nonneg_right price
    (Rat.natCast_nonneg (a:=(terminalWitnesses T x).length))
  have pos := Rat.mul_nonneg (Rat.natCast_nonneg (a:=q)) (Rat.le_of_lt t0)
  apply Rat.le_of_mul_le_mul_right _ t0
  have good := Rat.mul_nonneg p0 pos
  unfold witnessDensity at *
  grind
private theorem estimate_gap (q f a m h w d r : Nat) (t : Rat)
    (q0 : 0<q) (many : q≤2000*f) (jump : (m:Rat)≤2*precision*t)
    (om : (d:Rat)≤2*precision*(q:Rat)*t) (tail : (r:Rat)≤2*precision*(q:Rat)*t)
    (bound : q*a+f*(h-a-m)≤w) (paid : w≤q*(a+m)+d+r) :
    (h:Rat)≤(a:Rat)+13000*precision*t := by
  have all : q*(h-a-m)≤2000*(q*m+d+r) := by
    have add : f*(h-a-m)≤q*m+d+r := by rw [Nat.mul_add] at paid; omega
    have scale := Nat.mul_le_mul_right (h-a-m) many
    rw [Nat.mul_assoc] at scale
    omega
  have src := Rat.natCast_le_natCast.mpr all
  have same := Rat.natCast_le_natCast.mpr (show h≤h-a-m+a+m by omega)
  push_cast at src same
  have c := Rat.natCast_nonneg (a:=q)
  have comp := Rat.mul_le_mul_of_nonneg_left same c
  have maxStep := Rat.mul_le_mul_of_nonneg_left jump c
  have free := Rat.natCast_nonneg (a:=q*m)
  rw [Rat.natCast_mul] at free
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr q0)
  grind

/-- One physical pool, with initial loads. The omitted prefix is charged
only once, and interleaved zero moves do not need a menu-size test. -/
theorem cell_spread_seed {S : Fin q→Nat} {P T : List (Move q)}
    (law : Legal S (P++T)) (qLarge : 6000≤q)
    (t : Rat) (t0 : 0<t) (p0 : 0≤precision)
    (step : ∀ e∈P++T,(e.weight:Rat)≤2*precision*t)
    (choices : ∀ e∈P++T,0<e.weight→
      e.allowed.Nodup ∧ (99:Rat)/100000*(q:Rat)≤(e.allowed.length:Rat))
    (om : ∀ x,(omitted P (sees (terminalWitnesses T x)):Rat)≤2*precision*(q:Rat)*t)
    (tail : (weight T:Rat)≤2*precision*(q:Rat)*t) 
    (covered : ∀ x y,S x≤final S (P++T) y) (x y : Fin q) :
    (final S (P++T) x:Rat)≤(final S (P++T) y:Rat)+13000*precision*t := by
  let L := P++T
  let total := final S L
  let M := (2*precision*t).floor.toNat
  have pos : 0≤2*precision*t := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) p0) (Rat.le_of_lt t0)
  have maxJump : (M:Rat)≤2*precision*t := by
    have fp : 0≤(2*precision*t).floor := Rat.le_floor_iff.mpr (by simpa using pos)
    unfold M
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg fp]
    exact Rat.floor_le _
  have small (e : Move q) (em : e∈L) : e.weight≤M := by
    have p : (e.weight:Int)≤(2*precision*t).floor :=
      Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact step _ em)
    unfold M
    omega
  obtain ⟨a,_,least⟩ := finite_minimum (List.finRange q) (by simp; omega) total
  have low (w : Fin q) := least w (List.mem_finRange _)
  have paid := terminal_mass_bound law (total a) M (fun e em => small _ (List.mem_append_left _ em))
    (fun x => covered x a) a
  rw [Nat.max_self] at paid
  have q0 : 0<q := by omega
  by_cases got : S x<total x
  · obtain ⟨legal,finalEq,totalEq⟩ := law.eraseZeros
    have budget (e : Move q) (em : e∈L.filter positive) :
        e.allowed.Nodup ∧ q/1500≤e.allowed.length := by
      obtain ⟨here,ok⟩ := List.mem_filter.mp em
      obtain ⟨nd,enough⟩ := choices e here (of_decide_eq_true ok)
      have scaled : (q:Rat)≤1500*(e.allowed.length:Rat) := by grind
      have orig : q≤1500*e.allowed.length := Rat.natCast_le_natCast.mp (by push_cast; exact scaled)
      exact ⟨nd,by omega⟩
    have cap := max_total_charge legal x (by rw [finalEq]; exact got) (q/1500) (total a) M
      (fun y => by rw [finalEq]; exact low y)
      (fun e m => (budget e m).2) (fun e m => (budget e m).1)
      (fun e m => small e (List.mem_filter.mp m).1)
    rw [totalEq,finalEq] at cap
    exact Rat.le_trans (estimate_gap _ _ _ _ _ _ _ _ _ q0 (by omega) maxJump (om a) tail cap paid)
      (Rat.add_le_add_right.mpr (Rat.natCast_le_natCast.mpr (low y)))
  · have small : total x≤total y := Nat.le_trans (Nat.le_of_not_gt got) (covered x y)
    have h := Rat.natCast_le_natCast.mpr small
    have nn := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤13000 by decide +kernel) p0) (Rat.le_of_lt t0)
    exact Rat.le_trans h (by grind)

/-- One physical pool, zero adjustment. The omitted prefix is charged
only once, and interleaved zero moves do not need a menu-size test. -/
theorem cell_spread {P T : List (Move q)}
    (law : Legal (fun _ => 0) (P++T)) (qLarge : 6000≤q)
    (t : Rat) (t0 : 0<t) (p0 : 0≤precision)
    (step : ∀ e∈P++T,(e.weight:Rat)≤2*precision*t)
    (choices : ∀ e∈P++T,0<e.weight→
      e.allowed.Nodup ∧ (99:Rat)/100000*(q:Rat)≤(e.allowed.length:Rat))
    (om : ∀ x,(omitted P (sees (terminalWitnesses T x)):Rat)≤2*precision*(q:Rat)*t)
    (tail : (weight T:Rat)≤2*precision*(q:Rat)*t) (x y : Fin q) :
    (final (fun _ => 0) (P++T) x:Rat)≤(final (fun _ => 0) (P++T) y:Rat)+13000*precision*t :=
  cell_spread_seed law qLarge t t0 p0 step choices om tail (fun _ _ => Nat.zero_le _) x y

theorem final_shift (L : List (Move q)) (S : Fin q→Nat) (x : Fin q) :
    final S L x = S x + final (fun _ => 0) L x := by
  induction L generalizing S with
  | nil => exact (Nat.add_zero _).symm
  | cons e L ih =>
    change final (update S e) L x=S x+final (update (fun _ => 0) e) L x
    rw [ih,ih (update (fun _ => 0) e)]
    simp only [update,Nat.zero_add]
    omega
private theorem floor_le {s : Rat} (p : 0≤s) : (s.floor.toNat:Rat)≤s := by
  have fp : 0≤s.floor := Rat.le_floor_iff.mpr (by simpa using p)
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg fp]
  exact Rat.floor_le _

private theorem within_floor {s : Rat} {r : Nat} (l : (r:Rat)≤s) : r≤s.floor.toNat := by
  have e : (r:Int)≤s.floor := Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact l)
  omega

/-- A nonzero seed is uniformly covered when the original type has
substantial mass. This avoids assuming away the initial maximum in the
terminal lower estimate. -/
theorem cell_seed_covered {S : Fin q→Nat} {P T : List (Move q)}
    (law : Legal S (P++T)) (q0 : 0<q)
    (t : Rat) (t0 : 0<t) (p0 : 0≤precision) (tiny : precision≤(1:Rat)/1000)
    (seed : ∀ x,(S x:Rat)≤(11:Rat)/1000*t)
    (massive : (92:Rat)/100*t*(q:Rat)≤(weight (P++T):Rat))
    (step : ∀ e∈P++T,(e.weight:Rat)≤2*precision*t)
    (om : ∀ x,(omitted P (sees (terminalWitnesses T x)):Rat)≤2*precision*(q:Rat)*t)
    (tail : (weight T:Rat)≤2*precision*(q:Rat)*t) (x y : Fin q) :
    S x≤final S (P++T) y := by
  let M := (2*precision*t).floor.toNat
  let I := ((11:Rat)/1000*t).floor.toNat
  have init (i) : S i≤I := within_floor (seed i)
  by_cases below : S x≤final S (P++T) y
  · exact below
  have cheap := terminal_mass_bound law I M
    (fun e em => within_floor (step e (List.mem_append_left _ em))) init y
  have ix := init x
  rw [Nat.max_eq_right (show final S (P++T) y≤I by omega)] at cheap
  have bill := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_add_left _ _) cheap)
  push_cast at bill
  have tP := Rat.le_of_lt t0
  have qP : 0<(q:Rat) := Rat.natCast_pos.mpr q0
  have iq := Rat.mul_le_mul_of_nonneg_right
    (floor_le (Rat.mul_nonneg (show (0:Rat)≤11/1000 by decide +kernel) tP))
    (Rat.le_of_lt qP)
  have mq := Rat.mul_le_mul_of_nonneg_right
    (floor_le (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤2 by decide +kernel) p0) tP))
    (Rat.le_of_lt qP)
  have tp := Rat.mul_pos t0 qP
  have m := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt tp)
  have bad := om y
  exact False.elim (by unfold I M at bill; grind)

end BHPT.SmallCore.RegularGreedy
