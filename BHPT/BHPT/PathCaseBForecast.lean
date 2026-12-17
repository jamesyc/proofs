module
public import BHPT.PathCaseBFiniteRates
public import BHPT.PathCaseARemainder

@[expose] public section

namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble
variable {v g : Nat}

/-- Product errors telescope at unit scale, not exponentially in the
number of simultaneous occupancy/adjacency factors. -/
theorem unit_product_drift (W : List α) (f k : α→Rat) (ε : Rat)
    (f0 : ∀ x∈W,0≤f x ∧ f x≤1) (k0 : ∀ x∈W,0≤k x ∧ k x≤1)
    (d : ∀ x∈W,Box (f x-k x) ε) :
    (0≤(W.map f).prod ∧ (W.map f).prod≤1) ∧
    (0≤(W.map k).prod ∧ (W.map k).prod≤1) ∧
    Box ((W.map f).prod-(W.map k).prod) ((W.length:Rat)*ε) := by
  induction W with
  | nil => simp [Box,Rat.sub_self]; decide
  | cons a W ih =>
    have af := f0 a (by simp)
    have ak := k0 a (by simp)
    have ad := d a (by simp)
    obtain ⟨uf,uk,ud⟩ := ih (fun x h => f0 x (List.mem_cons_of_mem _ h))
      (fun x h => k0 x (List.mem_cons_of_mem _ h)) (fun x h => d x (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.natCast_add]
    have A := Rat.mul_nonneg af.1 uf.1
    have B := Rat.mul_nonneg ak.1 uk.1
    have C := Rat.mul_le_mul_of_nonneg_right af.2 uf.1
    have D := Rat.mul_le_mul_of_nonneg_right ak.2 uk.1
    refine ⟨⟨A,by simpa using Rat.le_trans C (by simpa using uf.2)⟩,
      ⟨B,by simpa using Rat.le_trans D (by simpa using uk.2)⟩,?_⟩
    have first : Box (f a*((W.map f).prod-(W.map k).prod)) ((W.length:Rat)*ε) := by
      have fx : Box (f a) 1 := ⟨by grind,af.2⟩
      simpa only [Rat.one_mul] using fx.mul ud
    have second : Box ((f a-k a)*(W.map k).prod) ε := by
      have kx : Box (W.map k).prod 1 := ⟨by grind,uk.2⟩
      simpa only [Rat.mul_one] using ad.mul kx
    have h := first.add second
    have e : f a*((W.map f).prod-(W.map k).prod)+(f a-k a)*(W.map k).prod =
        f a*(W.map f).prod-k a*(W.map k).prod := by
      simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.add_mul,Rat.neg_mul,Rat.mul_neg]
      grind
    rw [e] at h
    rw [Rat.add_mul,show ((1:Nat):Rat)=1 by rfl,Rat.one_mul]
    exact h

/-- Raw held-edge inclusion and one raw degree sample compare
actual post-payment neighbourhoods. No separate closeness of the
physical Stage-B graph is assumed. -/
theorem B_graph_debit_from_degree {L : LeafRoster v g} {H : Graph v}
    {P : List (Fin v × Fin v)} {PC q : Nat} (R : LeafRoster.BReceipt (L:=L) (H:=H) P PC q)
    (Q : Graph v) (s b : Nat)
    (held : ∀ x,edgeIncidence x (Remove Q H)≤s)
    (upper : ∀ x,H.degree x≤Q.degree x+b) (x : Fin v) :
    edits (List.finRange v) (AdjBit Q x) (AdjBit R.residual x)≤b+2*s+(PC+q+1) := by
  have bound := adjacent_edit_bound Q H x _ (List.nodup_finRange v)
  have eq := remainder_degree_close Q H x s b (held x) (upper x)
  have thisA : edits (List.finRange v) (AdjBit Q x) (AdjBit H x)≤b+2*s :=
    Nat.le_trans bound (by omega)
  exact Nat.le_trans (edits_chain _ _ _ _) (Nat.add_le_add thisA (R.graph_debit x))

theorem LeafRoster.BReceipt.head_degree {L : LeafRoster v g} {H : Graph v}
    {P : List (Fin v×Fin v)} {PC q : Nat} (R : LeafRoster.BReceipt (L:=L) (H:=H) P PC q) (x : Fin v) :
    L.headCount H R.bills x≤PC+q+1 := by
  have e := leaf_image_incidence x (R.bills.map LeafRoster.Bill.leafEdge)
  rw [List.map_map] at e
  have V (W : List (L.Bill H)) : tipIncidence x (W.map LeafRoster.Bill.leafEdge)=L.headCount H W x := by
    induction W with
    | nil => rfl
    | cons a W ih =>
      by_cases h : a.head=x
      · simp [tipIncidence,LeafRoster.Bill.leafEdge,LeafRoster.headCount,point,h] at ih ⊢
        omega
      · simpa [tipIncidence,LeafRoster.Bill.leafEdge,LeafRoster.headCount,point,h,Ne.symm h] using ih
  rw [V] at e
  change edgeIncidence x (R.bills.map LeafRoster.Bill.edge)=_ at e
  have b := R.degree x
  omega

end BHPT.PathCase
