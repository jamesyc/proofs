module
public import BHPT.SmallCoreAssistedMass
public import BHPT.SmallCoreEquitableColor

@[expose] public section

/-! The actual residual graph is decomposed into exactly p indexed
physical rows, so each can be delivered directly to an ordinary guest.
Empty rows remain in the table. -/
namespace BHPT.SmallCore
open Coloring SlotJoin

structure BalancedRows (H : Graph w) (p : Nat) where
  rows : Fin p→List (Edge w)
  matching : ∀ a,physicalMatching (rows a)
  nodup : ∀ a,(rows a).Nodup
  exact : ((List.finRange p).flatMap rows).Perm H.edges
  balanced : ∀ a b,(rows a).length ≤ (rows b).length+1

theorem physical_balanced_rows (H : Graph w) (p : Nat) (degree : ∀ x,H.degree x<p) :
    Nonempty (BalancedRows H p) := by
  classical
  obtain ⟨color,good⟩ := vizing H degree
  let partialColor (e : Edge w) := some (color e)
  have init : proper H partialColor := by
    intro e he f hf x ex fx c ec fc
    exact good e he f hf x ex fx ((Option.some.inj ec).trans (Option.some.inj fc).symm)
  obtain ⟨final,okay,domain,bal⟩ := equitable_partial init
  let row (c : Fin p) := (colorGraph H final c).edges
  have mem (c : Fin p) (e : Edge w) :
      e∈row c ↔ e∈H.edges ∧ final e=some c := by simp [row,colorGraph]
  have nd (c : Fin p) : (row c).Nodup := (colorGraph H final c).nodup
  have joined : ((List.finRange p).flatMap row).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun c _ => nd c,?_⟩
    refine (List.nodup_finRange p).imp_of_mem (fun {a b} _ _ ab e he f hf eq => ?_)
    subst f
    exact ab (Option.some.inj (((mem a e).mp he).2.symm.trans ((mem b e).mp hf).2))
  have exact : ((List.finRange p).flatMap row).Perm H.edges := by
    apply (List.perm_ext_iff_of_nodup joined H.nodup).mpr
    intro e
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨c,_,hc⟩
      exact ((mem c e).mp hc).1
    · intro he
      cases eq : final e with
      | none => exact (by simpa [partialColor] using (domain e).mp eq)
      | some c => exact ⟨c,List.mem_finRange _,(mem c e).mpr ⟨he,eq⟩⟩
  refine ⟨⟨row,?_,nd,exact,bal⟩⟩
  intro a e he f hf x xe xf
  exact okay _ ((mem a e).mp he).1 _ ((mem a f).mp hf).1 x xe xf a ((mem a e).mp he).2 ((mem a f).mp hf).2

namespace BalancedRows
variable {H : Graph w} {p : Nat} (B : BalancedRows H p)

theorem inside (j : Fin p) : B.rows j⊆H.edges := by
  intro e he
  exact B.exact.mem_iff.mp (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,he⟩)

theorem sum : Series (fun j => (B.rows j).length)=H.edges.length := by
  have exact := B.exact.length_eq
  rw [List.flatMap_def,List.length_flatten,List.map_map] at exact
  unfold Series
  simpa only [List.finRange,List.map_ofFn,Function.comp_def] using exact

theorem each_large (mass : p*(p/3+1)<H.edges.length) (a : Fin p) :
    p/3<(B.rows a).length := by
  have h := series_le (fun j => (B.rows j).length) (fun _ => (B.rows a).length+1)
    (fun j => B.balanced j a)
  rw [B.sum,series_const] at h
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le mass h))

end BalancedRows

structure PassiveRows (H : Graph w) (p : Nat) extends BalancedRows H p where
  fit : ∀ j,(rows j).length≤p
  stock : 100≤p → ∀ j,p/3<(rows j).length

/-- Small physical residual: produce the exact balanced row table that
the ordinary-family side consumes, without assuming its degree cap. -/
theorem small_assisted_rows (P C : List (Fin w)) (nd : (P++C).Nodup) (p0 : 0<P.length)
    (ratio : 8*C.length≤P.length)
    (A : AssistedPayments (cliqueZone (P++C)) (P++C) C.length (P++C).length) :
    Nonempty (PassiveRows A.residual P.length) := by
  obtain ⟨B⟩ := physical_balanced_rows _ _ (small_residual_degree P C nd p0 A)
  refine ⟨⟨B,?_,?_⟩⟩
  · intro j
    have h := physical_row_stock (B.nodup j) (B.matching j) (P++C) (fun e he =>
      cliqueZone_support _ ((mem_debitForest.mp (B.inside j he)).1))
    have h' := Nat.le_trans h (Nat.le_of_eq (show (P++C).length=P.length+C.length from List.length_append))
    omega
  · intro large
    exact B.each_large (A.residual_many P C nd (cliqueZone_le_append P C) ratio large)

/-- Large physical residual: same conclusion, with the explicit outside
edge receipt for every assisted label. -/
theorem large_assisted_rows (P C : List (Fin w)) (nd : (P++C).Nodup) (p0 : 0<P.length)
    (ratio : 8*C.length≤P.length)
    (A : AssistedPayments (cutZone P C) P C.length (P++C).length)
    (outsidePaid : ∀ x∈C,∃ e∈A.paid,endpoint e x) :
    Nonempty (PassiveRows A.residual P.length) := by
  obtain ⟨B⟩ := physical_balanced_rows _ _ (large_residual_degree P C nd p0 A outsidePaid)
  refine ⟨⟨B,?_,?_⟩⟩
  · intro j
    have h := physical_row_stock (B.nodup j) (B.matching j) (P++C) (fun e he =>
      cutZone_support P C ((mem_debitForest.mp (B.inside j he)).1))
    have h' := Nat.le_trans h (Nat.le_of_eq (show (P++C).length=P.length+C.length from List.length_append))
    omega
  · intro large
    exact B.each_large (A.residual_many P C nd (cliqueZone_le_cut P C nd) ratio large)

end BHPT.SmallCore
