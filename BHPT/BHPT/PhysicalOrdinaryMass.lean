module
public import BHPT.PhysicalOrdinaryInventory
public import BHPT.TerminalDegreeCompose

@[expose] public section

/-! A single deterministic charge for the missing skeleton/direct
rows and all secondary roles. Normalization uses the original host
denominator, never the residual number of admissible atoms. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

open PinMerge Binary Coins Nibble PinColor
variable {v g K n : Nat} {F : Family g} {U D : AtomDecomposition F K} {R : D.Expansion}
variable {X : U.Scaffold v} {J : TipBook R X n}
variable {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)


open FamilyAnchorState BulkBoard TerminalMoments
private theorem compare_stock {N e x d m a u V k Q budget : Rat}
    (pos : 0<V) (e0 : 0≤e) (d0 : 0≤d)
    (ready : 2*(x*k*V) ≤ 2*N+V*d)
    (u0 : 0≤u) (u1 : u≤V*m) (loss : e*(2*(V*m))/(V*V)≤a)
    (result : (N-e)*(2*u)/(V*V)-budget≤Q) :
    (2*k)*V⁻¹*(x*u)-(d*m+a+budget)≤Q := by
  have h := Rat.mul_le_mul_of_nonneg_right ready u0
  have h' := Rat.mul_le_mul_of_nonneg_left u1 (Rat.mul_nonneg (Rat.le_of_lt pos) d0)
  have h'' := Rat.mul_le_mul_of_nonneg_left u1 (Rat.mul_nonneg (by decide : (0:Rat)≤2) e0)
  have v2 := Rat.mul_pos pos pos
  have tail := Rat.mul_le_mul_of_nonneg_right loss (Rat.le_of_lt v2)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt v2)] at tail
  apply Rat.le_trans _ result
  apply Rat.le_of_mul_le_mul_right _ v2
  have neg (a b c : Rat) : (a-b)*c=a*c-b*c := by grind
  rw [neg,neg ((N-e)*(2*u)/(V*V)),Rat.div_mul_cancel (Rat.ne_of_gt v2)]
  have clean : 2*k*V⁻¹*(x*u)*(V*V)=2*(x*k*V)*u := by
    calc
      _ = 2*(x*k*V)*u*(V⁻¹*V) := by grind
      _ = _ := by rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),Rat.mul_one]
  rw [clean]
  grind

theorem lower_ordinary_degree {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (Y : NativeAnchorState D v (X.oldSlots O) (X.oldEdges O))
    (sat : totalEdges F=hostBudget n) (done : Y.cur.done)
    {reach pair load charge : Nat} (status : Y.ShortReady X.hub reach pair load charge)
    (s : Nat) (small : ∀ i,(U i).skeleton.length≤s)
    {w : Nat} {L : Fin g→Nat} (cost : D.Costed w v L) (w0 : 0<w) (guests : g≤2*v)
    {c : Nat} (G : BulkBoard R v c) (y : Fin v) (Q budget : Rat)
    (measured : (G.ordinaryEdges-linkCharge D)*(2*anchorSum (fun z=>J.book.residual y z/C.stock))/
      ((v:Rat)*(v:Rat))-budget≤Q) :
    ((v-1:Nat):Rat)*(v:Rat)⁻¹*((C.stock-C.leaf)*anchorSum (T.colors.ideal y)) -
      ((((X.columnCap*s+load+charge:Nat):Rat)*C.stock⁻¹+(2*C.stock⁻¹/(w:Rat))*(v:Rat))+budget)≤Q := by
  have h := T.saturated_lower_stock O Y sat done status s small
  rw [inventory_ordinary (J:=J) G] at h
  have a := sum_nonneg (List.finRange v) (T.colors.ideal y)
    (fun z _ => Rat.le_trans (Rat.le_of_lt C.δ0) (T.colors.ideal_floor y z))
  have b := rat_sum_map_le (List.finRange v) (T.colors.ideal y) (fun _ => C.stock⁻¹)
    (fun z _ => TailProbe.ideal_le_stock_inverse T.colors y z)
  rw [rat_sum_const,List.length_finRange] at b
  have prior := secondary_degree_fee cost w0 1 (Nat.le_refl 1) cost.one guests y
    (Rat.le_of_lt (Rat.inv_pos.mpr (SColorTargets.stock_pos (C:=C))))
  have one (a : Rat) : a/1=a := by rw [←Rat.mul_one (a/1),Rat.div_mul_cancel (by decide : (1:Rat)≠0)]
  rw [Rat.natCast_ofNat,one] at prior
  have k : v-1=2*n := by have := J.order; omega
  rw [k,Rat.natCast_mul,Rat.natCast_ofNat]
  have e0 : 0≤linkCharge D := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  exact compare_stock (Rat.natCast_pos.mpr J.v0) e0 Rat.natCast_nonneg h a b prior measured

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
