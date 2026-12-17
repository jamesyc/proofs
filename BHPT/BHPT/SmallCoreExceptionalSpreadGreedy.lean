module
public import BHPT.SmallCoreHeavyWideGreedy
public import BHPT.SmallCoreExceptionalSpreadRelaxed

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open SafePairs RegularGreedy

private theorem rowMass_cast (A : List α) (w : α→Nat) :
    rowMass A (fun i => (w i:Rat))=(mass A w:Rat) := by
  induction A with
  | nil => rfl
  | cons a K ih =>
    simp only [rowMass,mass,List.map_cons,List.sum_cons,Rat.natCast_add] at *
    rw [ih]

/-- Real one-pool final spread loads, including an uneven initial
sample and odd number of labels. Every move in L is a legal native
least-load decision. No arithmetic rounding of the reserve demand
has been assumed. -/
theorem spread_greedy_band {d : Nat} {S : Fin d→Nat} {L : List (Move d)}
    (law : Legal S L) (d2 : 2≤d) (p : Nat)
    (initial : ∀ x,(S x:Rat)≤21*(p:Rat))
    (sumLow : 100*(p:Rat)*(d:Rat)≤((mass (List.finRange d) S+weight L : Nat):Rat))
    (sumHigh : ((mass (List.finRange d) S+weight L : Nat):Rat)≤(100*(p:Rat)+(p:Rat)/1000000)*(d:Rat))
    (small : ∀ e∈L,(e.weight:Rat)≤(p:Rat)/10000)
    (many : ∀ e∈L,d/2≤e.allowed.length) (nd : ∀ e∈L,e.allowed.Nodup)
    (lost : ∀ x,(omitted L (allowedAt x):Rat)≤(p:Rat)/20000*(d:Rat)) :
    ∀ x,100*(p:Rat)-(p:Rat)/1000≤(final S L x:Rat) ∧
      (final S L x:Rat)≤100*(p:Rat)+(p:Rat)/1000 := by
  let ρ : Rat := 1/2000000
  let t : Rat := 100*(p:Rat)
  have p0 : (0:Rat)≤(p:Rat) := Rat.natCast_nonneg
  have t0 : 0≤t := Rat.mul_nonneg (by decide) p0
  have width : ∀ x y,(final S L x:Rat)≤(final S L y:Rat)+(11:Rat)/20000*(p:Rat) := by
    have hk : d≤3*(d/2) := by omega
    have scalar : (21/100:Rat)+3*ρ<1 := by decide +kernel
    have seed (x : Fin d) : (S x:Rat)≤(21/100:Rat)*t := by
      rw [show (21/100:Rat)*t=21*(p:Rat) by
        unfold t; rw [←Rat.mul_assoc,show (21/100:Rat)*100=21 by decide +kernel]]
      exact initial x
    have stable (e : Move d) (em : e∈L) : (e.weight:Rat)≤2*ρ*t := by
      have eQ : 2*ρ*t=(p:Rat)/10000 := by
        unfold ρ t
        rw [←Rat.mul_assoc,show (2:Rat)*(1/2000000)*100=1/10000 by decide +kernel]
        simp [Rat.div_def,Rat.mul_comm]
      rw [eQ]; exact small e em
    have skipped (x : Fin d) : (omitted L (allowedAt x):Rat)≤ρ*t*(d:Rat) := by
      have eQ : ρ*t=(p:Rat)/20000 := by
        unfold ρ t
        rw [←Rat.mul_assoc,show (1/2000000:Rat)*100=1/20000 by decide +kernel]
        simp [Rat.div_def,Rat.mul_comm]
      rw [eQ]; exact lost x
    have m := one_pool_general_gap law d2 3 hk ρ t (21/100) 1 (by decide +kernel) scalar t0
      seed (.inr (by simpa only [Rat.one_mul,t] using sumLow)) stable many nd skipped
    simpa only [ρ,t,←Rat.mul_assoc,show (3*(3:Nat)+2:Rat)*(1/2000000)*100=11/20000 by decide +kernel] using m
  let A := List.finRange d
  let B := (11:Rat)/20000*(p:Rat)
  have bookkeeping : rowMass A (fun x => (final S L x:Rat)) =
      ((mass (List.finRange d) S+weight L:Nat):Rat) := by
    rw [rowMass_cast,total_final]
  have dPos := Rat.natCast_pos.mpr (show 0<d by omega)
  intro x
  have cap := rowMass_le A (fun y => (final S L y:Rat)) (fun _ => (final S L x:Rat)+B)
    (fun y _ => width y x)
  have bot := rowMass_le A (fun _ => (final S L x:Rat)-B) (fun y => (final S L y:Rat))
    (fun y _ => by have h := width x y; change _≤_ ; dsimp [B]; grind)
  rw [rowMass_const,bookkeeping] at cap bot
  simp only [A,List.length_finRange] at cap bot
  change _≤((final S L x:Rat)+B)*(d:Rat) at cap
  change ((final S L x:Rat)-B)*(d:Rat)≤_ at bot
  have low := Rat.le_of_mul_le_mul_right (Rat.le_trans sumLow cap) dPos
  have high := Rat.le_of_mul_le_mul_right (Rat.le_trans bot sumHigh) dPos
  have h : B≤(p:Rat)/1000 := by
    simpa [B,Rat.div_def,Rat.mul_comm] using Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (11:Rat)/20000≤1/1000) p0
  have h' : (p:Rat)/1000000+B≤(p:Rat)/1000 := by
    change (p:Rat)/1000000+(11:Rat)/20000*(p:Rat)≤(p:Rat)/1000
    rw [Rat.div_def,Rat.div_def]
    grind
  exact ⟨by grind,by grind⟩

end BHPT.SmallCore.ExceptionalSpread
