module
public import BHPT.AtomBulkFinishIncRoot

@[expose] public section

/-! # Free roles and fixed boundary roles partition the incidence -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

def localDegree (S : AtomTemplate v g) (x : Fin S.free) :=
  S.graph.degree (Fin.castAdd S.fixed x)

def incidenceValue (S : AtomTemplate v g) (z : Fin v) (x : Fin S.free) (y : Fin v) :=
  if y=z then (localDegree S x:Rat) else 0

theorem free_line (T : AtomRealization S) (x : Fin S.free) :
    ((List.finRange S.free).map fun t => incidenceValue S (T.atFree x) t (T.atFree t)).sum =
      (localDegree S x:Rat) := by
  apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange x)
    (fun t => (localDegree S t:Rat)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases eq : t=x
  · rw [eq,incidenceValue,ite_eq_left rfl,ite_eq_left rfl]
  have off : T.atFree t≠T.atFree x := fun h => eq
    (Fin.ext (congrArg (fun u : Fin (S.free+S.fixed) => u.val) (T.embedding.injective h)))
  rw [incidenceValue,ite_eq_right off,ite_eq_right eq]

theorem fixed_line (T : AtomRealization S) (i : Fin S.fixed) :
    (((List.finRange S.fixed).map fun k => contact S k (S.anchor i)).sum:Rat)=1 := by
  rw [PinColor.cast_sum_nat,List.map_map]
  apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange i)
    (fun _ => 1))
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_def,contact]
  by_cases e : t=i
  · rw [e,ite_eq_left rfl,ite_eq_left rfl,Rat.natCast_ofNat]
  have off : S.anchor t≠S.anchor i := by
    rw [←T.attends t,←T.attends i]
    exact fun h => e (Fin.ext (Nat.add_left_cancel (congrArg Fin.val (T.embedding.injective h))))
  rw [ite_eq_right e,ite_eq_right off,Rat.natCast_ofNat]

theorem tuple_degree (T : AtomRealization S) (A : RootedBulk S) (inc : S.freeIncident) (z : Fin v) :
    (count T.edges (fun e => backupTouches e z):Rat)=
      ((List.finRange S.free).map fun x => incidenceValue S z x (T.atFree x)).sum+
        (((List.finRange S.fixed).map fun i => contact S i z).sum:Rat) := by
  have noneFree (y) (h : ∀x,T.atFree x≠y) :
      ((List.finRange S.free).map fun x => incidenceValue S y x (T.atFree x)).sum=0 := by
    simp only [incidenceValue,h,ite_false,rat_sum_const,Rat.mul_zero]
  have noneFixed (y) (h : ∀i,S.anchor i≠y) :
      ((List.finRange S.fixed).map fun i => contact S i y).sum=0 := by
    simp only [contact,h,ite_false,DegreeLedger.sum_map_const,Nat.zero_mul]
  by_cases h : ∃ x,T.atFree x=z
  · obtain ⟨x,rfl⟩ := h
    rw [free_line,noneFixed _ (fun i => Ne.symm (free_not_fixed T x i)),Rat.natCast_ofNat,
      Rat.add_zero,AtomRealization.atFree,image_degree]
    rfl
  have miss := not_exists.mp h
  rw [noneFree _ miss,Rat.zero_add]
  by_cases b : ∃ i,S.anchor i=z
  · obtain ⟨i,rfl⟩ := b
    rw [fixed_line T,←T.attends i,image_degree,fixed_degree A inc,Rat.natCast_ofNat]
  rw [noneFixed _ (not_exists.mp b),outside_degree T _ miss (not_exists.mp b)]

end BHPT.AtomPrep.PinMerge
