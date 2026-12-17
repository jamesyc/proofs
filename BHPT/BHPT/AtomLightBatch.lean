module
public import BHPT.AtomReadVariance

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

/-- One fixed signed coefficient array in the common exposure.
The row and total read budgets are assumptions to be instantiated by
the real incidence geometry, not asserted for arbitrary tests. -/
structure LightWatch (α : Type) [DecidableEq α] where
  terms : List (RangedRead α)
  scale : Rat
  slack : Rat
  power : Nat
  rowCap : Rat
  budget : Rat
  scaleNonneg : 0≤scale
  slackNonneg : 0≤slack
  powerPos : 0<power
  rowNonneg : 0≤rowCap
  step : scale*rowCap≤1/2
  squares : 2*scale*scale*rowCap*budget≤1/2

def LightWatch.watch (t : LightWatch α) (neg : Bool) : TailTest α where
  sample w := if neg then -scoreOf t.terms w else scoreOf t.terms w
  width := addressWidth t.terms
  scale := t.scale
  slack := t.slack
  power := t.power
  scaleNonneg := t.scaleNonneg
  slackNonneg := t.slackNonneg
  powerPos := t.powerPos

def LightWatch.staticBudget (t : LightWatch α) (L : List α) : Prop :=
  (∀ a∈L,addressWidth t.terms a≤t.rowCap) ∧
  rangeTotal L t.terms≤t.budget

theorem LightWatch.certified (t : LightWatch α) (L : List α) (h : t.staticBudget L)
    (neg : Bool) : (t.watch neg).Certified L := by
  constructor
  · intro a _
    cases neg
    · exact read_score_spread t.terms a
    · intro ω
      have D := read_score_spread t.terms a ω
      exact ⟨by change -scoreOf t.terms (put ω a true)≤-scoreOf t.terms (put ω a false)+addressWidth t.terms a; grind,
        by change -scoreOf t.terms (put ω a false)≤-scoreOf t.terms (put ω a true)+addressWidth t.terms a; grind⟩
  · refine ⟨fun a ha => Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h.1 a ha) t.scaleNonneg) t.step,?_⟩
    have s := squared_width_budget (fun _ => 1) L t.terms
      (fun _ _ => ⟨by decide, Rat.le_refl⟩) t.scale t.rowCap t.budget t.scaleNonneg t.rowNonneg h.1 h.2
    simp only [Rat.mul_one] at s
    exact Rat.le_trans s t.squares

def twoSided (U : List (LightWatch α)) : List (TailTest α) :=
  U.flatMap (fun t => [t.watch false,t.watch true])

theorem two_sided_length (U : List (LightWatch α)) : (twoSided U).length=2*U.length := by
  induction U with
  | nil => rfl
  | cons t U ih =>
    change ([t.watch false,t.watch true]++twoSided U).length = _
    simp only [List.length_append,ih,List.length_cons,List.length_nil,Nat.mul_succ]
    omega

theorem exp_neg (p : α→Rat) (L : List α) (f : (α→Bool)→Rat) :
    expectation p L (fun ω => -f ω) = -expectation p L f := by
  have e : (fun ω => -f ω)=(fun ω => (-1:Rat)*f ω) := funext (fun _ => by grind)
  rw [e,exp_scale]
  grind

/-- A common outcome for both signs of every listed test, with
explicit deviations from the actual means. No test may be added
after the outcome is selected. -/
theorem simultaneous_light_arrays (p : α→Rat) (L : List α) (nd : L.Nodup)
    (law : ∀ a∈L,0≤p a ∧ p a≤1) (U : List (LightWatch α))
    (pay : ∀ t∈U,t.staticBudget L)
    (cost : ∀ t∈U,8*(U.length:Rat)+1≤(t.watch false).cost) :
    ∃ ω∈outcomes L,∀ t∈U,
      scoreOf t.terms ω-expectation p L (scoreOf t.terms)<t.slack ∧
      expectation p L (scoreOf t.terms)-scoreOf t.terms ω<t.slack := by
  let T := twoSided U
  have cert (t : TailTest α) (h : t∈T) : t.Certified L := by
    obtain ⟨q,hq,eq⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
    rcases eq with rfl|rfl
    · exact q.certified L (pay q hq) false
    · exact q.certified L (pay q hq) true
  have c (t : TailTest α) (h : t∈T) : 4*(T.length:Rat)+1≤t.cost := by
    obtain ⟨q,hq,eq⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
    have same : 4*(T.length:Rat)+1=8*(U.length:Rat)+1 := by
      change 4*((twoSided U).length:Rat)+1=_
      rw [two_sided_length,Rat.natCast_mul,Rat.natCast_ofNat]
      grind
    rw [same]
    rcases eq with rfl|rfl <;> exact cost q hq
  obtain ⟨ω,hw,result⟩ := joint_tails p L nd law T cert c
  refine ⟨ω,hw,?_⟩
  intro t ht
  have a : t.watch false∈T := List.mem_flatMap.mpr ⟨t,ht,by simp⟩
  have b : t.watch true∈T := List.mem_flatMap.mpr ⟨t,ht,by simp⟩
  have pass := result _ b
  change -scoreOf t.terms ω-expectation p L (fun w => -scoreOf t.terms w)<t.slack at pass
  rw [exp_neg] at pass
  exact ⟨result _ a,by grind⟩

end BHPT.Coins
