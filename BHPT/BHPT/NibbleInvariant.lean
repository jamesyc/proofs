module
public import BHPT.NibbleAssembly
public import BHPT.NibblePersistentDrift

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def originalObservation (G : Hypergraph v m) (a : Fin m→Rat) (f : Factor v m) : Rat :=
  f.base+rowStock (initial G) f.site (fun e => a e*(f.value e-f.base))

def initialiseFactor (G : Hypergraph v m) (a : Fin m→Rat) (f : Factor v m) : Factor v m :=
  {f with ref := originalObservation G a f}

theorem observation_convex (G : Hypergraph v m) (a : Fin m→Rat) (f : Factor v m)
    (C : Rat) (base : Box f.base C) (vals : ∀ e,Box (f.value e) C)
    (nonneg : ∀ e,0≤a e) (cap : rowStock (initial G) f.site a≤1) :
    Box (originalObservation G a f) C := by
  let L := tracked (initial G) f.site
  let w := (L.map a).sum
  have g : Box ((L.map fun e => a e*f.value e).sum) ((L.map fun e => a e*C).sum) :=
    sum_box L _ _ (fun e _ => by
      have h := (Box.abs_self (a e)).mul (vals e)
      simpa only [Rat.abs_of_nonneg (nonneg e)] using h)
  have v : (L.map fun e => a e*C).sum=C*w := by
    have e : (fun e => a e*C)=(fun e => C*a e) := funext (fun e => Rat.mul_comm ..)
    rw [e,rat_sum_map_scale]
  rw [v] at g
  have wa : w≤1 := cap
  have w0 : 0≤1-w := by grind
  have zm := (Box.abs_self (1-w)).mul base
  rw [Rat.abs_of_nonneg w0] at zm
  have joined := zm.add g
  have calc' : originalObservation G a f=(1-w)*f.base+(L.map fun e => a e*f.value e).sum := by
    change f.base+(L.map fun e => a e*(f.value e-f.base)).sum=_
    have mul : (fun e => a e*(f.value e-f.base))=(fun e => a e*f.value e-f.base*a e) :=
      funext (fun e => by grind)
    rw [mul,rat_sum_map_sub,rat_sum_map_scale]
    grind
  have ex : (1-w)*C+C*w=C := by grind
  rw [calc',←ex]
  exact joined

def residualTime (s : Rat) (B j : Nat) : Rat := s^((B-1)*j)

theorem residualTime_next (s : Rat) (s0 : 0<s) (B j : Nat) :
    residualTime s B (j+1)=s^(B-1)*residualTime s B j := by
  unfold residualTime
  rw [Nat.mul_succ,←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt s0)]
  rw [Rat.zpow_natCast,Rat.zpow_natCast,Rat.mul_comm]

theorem stock_empty_retired (S : State G) {x : Fin v} (f : Fin m→Rat) (h : S.active x=false) :
    rowStock S x f=0 := by
  have pr : tracked S x=[] := List.eq_nil_iff_forall_not_mem.mpr (fun e he => by
    have h' := tracked_mem.mp he
    have c := List.all_eq_true.mp h'.1 x h'.2
    simp [h] at c)
  simp [rowStock,pr]

theorem factor_stock_rescale (S : State G) (x : Fin v) (f : Fin m→Rat) (d : Rat) :
    rowStock S x (fun e => f e/d)=rowStock S x f/d := by
  simp only [Rat.div_def]
  rw [Rat.mul_comm _ d⁻¹]
  apply tracked_scale
  intro e _
  rw [Rat.mul_comm]

/-- Inactive rows are zero. An active row tracks its original weighted
stock with the expected power of s; the same invariant controls both
positive total load and signed observable first moments. -/
def StockRowInvariant (S : State G) (x : Fin v) (f : Fin m→Rat) (s : Rat) (B j : Nat)
    (ε : Rat) : Prop :=
  S.active x=true →
    Box (rowStock S x f-residualTime s B j*rowStock (initial G) x f) ((j:Rat)*ε)

theorem stock_row_initial (G : Hypergraph v m) (x : Fin v) (f : Fin m→Rat)
    (s : Rat) (B : Nat) (ε : Rat) : StockRowInvariant (initial G) x f s B 0 ε := by
  intro _
  unfold residualTime
  simp only [Nat.mul_zero,Rat.pow_zero,Rat.one_mul,Rat.sub_self,Rat.natCast_ofNat,Rat.zero_mul]
  exact ⟨by grind,Rat.le_refl⟩

/-- A single row estimate extends the invariant using the actual next
state. It does not require independence of survival at the row vertex
from any tested support; the outer hypothesis only tests the resulting
row when that vertex survives. -/
theorem stock_row_next (S : State G) (x : Fin v) (f : Fin m→Rat) (s : Rat) (B j : Nat) (ε : Rat)
    (s0 : 0<s) (s1 : s≤1) (ε0 : 0≤ε)
    (known : StockRowInvariant S x f s B j ε)
    (ω : Address v m→Bool) (local' : Box (survivalScore S (rowTerms S x f) ω-s^(B-1)*rowStock S x f) ε) :
    StockRowInvariant (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) x f s B (j+1) ε := by
  intro alive
  have stable : liveAfter S x ω=true := alive
  have h := known (next_subset S _ _ alive)
  rw [surviving_row S x f ω stable] at local'
  have sp := Rat.pow_nonneg (n := B-1) (Rat.le_of_lt s0)
  have sc : s^(B-1)≤1 := by
    induction B-1 with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ i ih =>
      have q := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt s0)
      rw [Rat.pow_succ,Rat.one_mul] at *
      exact Rat.le_trans q s1
  have p := (Box.abs_self (s^(B-1))).mul h
  rw [Rat.abs_of_nonneg sp] at p
  have total := local'.add p
  have e : (rowStock (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) x f-s^(B-1)*rowStock S x f)+
      s^(B-1)*(rowStock S x f-residualTime s B j*rowStock (initial G) x f) =
      rowStock (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) x f-
        residualTime s B (j+1)*rowStock (initial G) x f := by rw [residualTime_next s s0 B j]; grind
  rw [e] at total
  have n0 := Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(j:Rat)) ε0
  have cap := Rat.mul_le_mul_of_nonneg_right sc n0
  exact total.weaken (by rw [Rat.natCast_add]; grind)

theorem stock_row_rescale (S : State G) (x : Fin v) (f : Fin m→Rat) (s : Rat) (B j : Nat)
    (ε : Rat) (s0 : 0<s) (tracked : StockRowInvariant S x f s B j ε) (alive : S.active x=true) :
    Box (rowStock S x (fun e => f e/residualTime s B j)-rowStock (initial G) x f)
      (((j:Rat)*ε)/residualTime s B j) := by
  let q := residualTime s B j
  have q0 : 0<q := Rat.pow_pos s0
  have qi0 := Rat.le_of_lt (Rat.inv_pos.mpr q0)
  have qeq := Rat.inv_mul_cancel q (Rat.ne_of_gt q0)
  have mul := (Box.abs_self q⁻¹).mul (tracked alive)
  rw [Rat.abs_of_nonneg qi0] at mul
  rw [factor_stock_rescale]
  change Box (rowStock S x f/q-rowStock (initial G) x f) ((j:Rat)*ε/q)
  have e : q⁻¹*(rowStock S x f-q*rowStock (initial G) x f)
       =rowStock S x f/q-rowStock (initial G) x f := by rw [Rat.div_def]; grind
  have v : q⁻¹*((j:Rat)*ε)=((j:Rat)*ε)/q := by rw [Rat.div_def,Rat.mul_comm]
  change Box (q⁻¹*(rowStock S x f-q*rowStock (initial G) x f)) (q⁻¹*((j:Rat)*ε)) at mul
  rwa [e,v] at mul

end BHPT.Nibble
