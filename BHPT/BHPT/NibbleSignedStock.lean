module
public import BHPT.NibbleLiveCount
public import BHPT.TailScale

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def negateTerms (T : List (SurvivalTerm v)) : List (SurvivalTerm v) :=
  T.map fun t => (t.1,-t.2)

theorem siteLoad_negate (T : List (SurvivalTerm v)) (x : Fin v) :
    siteLoad (negateTerms T) x=siteLoad T x := by
  unfold siteLoad negateTerms
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp [Rat.abs_neg]

theorem survivalScore_negate (S : State G) (T : List (SurvivalTerm v)) :
    survivalScore S (negateTerms T) = fun ω => -survivalScore S T ω := by
  funext ω
  induction T with
  | nil => change 0=-(0:Rat); grind
  | cons t T ih =>
    let read (t : SurvivalTerm v) := indicator (t.1.all
      (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x))))
    change (-t.2)*read t+survivalScore S (negateTerms T) ω =
      -(t.2*read t+survivalScore S T ω)
    rw [ih]
    grind

theorem TailScale.resolve_bound (q : TailScale) (z : Rat) (h : q.cost*z≤2) : z≤q.loss := by
  have a : 0<(q.order:Rat) := Rat.natCast_pos.mpr q.order0
  have b : 0≤q.error/(q.order:Rat) := Rat.mul_nonneg q.error0 (Rat.le_of_lt (Rat.inv_pos.mpr a))
  have c := Rat.mul_nonneg q.scale0 b
  have pos : 0<q.cost := Rat.pow_pos (by grind)
  apply Rat.le_of_mul_le_mul_right _ pos
  change z*q.cost≤(2/q.cost)*q.cost
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm]
  exact h

theorem signed_stock_tail (S : State G) (T : List (SurvivalTerm v)) (p : Address v m→Rat)
    (law : ∀ a,0≤p a ∧ p a≤1)
    (B : Nat) (R M : Rat) (R0 : 0≤R) (M0 : 0≤M)
    (stock : ∀ x,siteLoad T x≤M) (rank : ∀ a,(readSites G a).length≤B)
    (rate : ∀ x,(((addresses v m).filter fun a => decide (x∈readSites G a)).map p).sum≤R)
    (q : TailScale)
    (jump : q.scale*((B:Rat)*M)≤1/2)
    (var : 2*q.scale*q.scale*((B:Rat)*R*M*((List.finRange v).map (siteLoad T)).sum)≤1/2)
    (b : Bool) :
    expectation p (addresses v m)
      (upperEvent (signed b (survivalScore S T))
        (expectation p (addresses v m) (signed b (survivalScore S T))) q.error)≤q.loss := by
  apply q.resolve_bound
  let Rw := if b then T else negateTerms T
  have same : siteLoad Rw=siteLoad T := by
    funext x
    cases b
    · exact siteLoad_negate T x
    · rfl
  have eq : survivalScore S Rw=signed b (survivalScore S T) := by
    cases b
    · exact survivalScore_negate S T
    · rfl
  rw [←eq]
  exact stock_tail S Rw (addresses v m) (addresses_nodup v m) p (fun a _ => law a)
    B R M R0 M0 (fun x => by rw [same]; exact stock x) (fun a _ => rank a) rate
    q.scale q.error q.scale0 q.error0 q.order q.order0 jump
    (by rw [same]; exact var)

end BHPT.Nibble
