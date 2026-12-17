module
public import BHPT.SmallCorePhysicalPairStock

@[expose] public section

/-! Convert genuine low-vertex damage charges into the missing-pair
count, per-tail and per-head sparse-list caps, and total missing
stock of an entire original regular-block row. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native
open BipartiteCopies.Prescribed
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem forbidden_color_mem (L : Fin b→Fin b→Prop) {x y : Fin b} :
    y∈forbiddenColors L x↔¬L x y := by
  classical simp [forbiddenColors]

theorem forbidden_side_mem (L : Fin b→Fin b→Prop) {x y : Fin b} :
    x∈forbiddenSide L y↔¬L x y := by
  classical simp [forbiddenSide]

/-- Same damage graph drives both independent degree bounds. -/
theorem missing_palette_caps (H damage : Graph (m+1+p)) (i j : Fin Z.l)
    (ca cb : Nat)
    (claim : ∀ x y,¬Z.pairAvailable H i j x y→
      damage.Adj ((Z.regLoc i).toFun x) ((Z.regLoc j).toFun y))
    (capA : ∀ x,damage.degree ((Z.regLoc i).toFun x)≤ca)
    (capB : ∀ y,damage.degree ((Z.regLoc j).toFun y)≤cb) :
    (∀ x,(forbiddenColors (Z.pairAvailable H i j) x).length≤ca) ∧
      ∀ y,(forbiddenSide (Z.pairAvailable H i j) y).length≤cb := by
  classical
  constructor
  · intro x
    let L := (forbiddenColors (Z.pairAvailable H i j) x).map (Z.regLoc j).toFun
    have nd : L.Nodup := List.pairwise_map.mpr
      (((List.nodup_finRange _).filter _).imp (fun ne eq => ne ((Z.regLoc j).injective eq)))
    have h := adjacent_label_count damage ((Z.regLoc i).toFun x) L nd (by
      intro a am
      obtain ⟨y,ym,rfl⟩ := List.mem_map.mp am
      exact claim _ _ ((forbidden_color_mem _).mp ym))
    rw [List.length_map] at h
    exact Nat.le_trans h (capA x)
  · intro y
    let L := (forbiddenSide (Z.pairAvailable H i j) y).map (Z.regLoc i).toFun
    have nd : L.Nodup := List.pairwise_map.mpr
      (((List.nodup_finRange _).filter _).imp (fun ne eq => ne ((Z.regLoc i).injective eq)))
    have h := adjacent_label_count damage ((Z.regLoc j).toFun y) L nd (by
      intro a am
      obtain ⟨x,xm,rfl⟩ := List.mem_map.mp am
      exact damage.adj_symm (claim _ _ ((forbidden_side_mem _).mp xm)))
    rw [List.length_map] at h
    exact Nat.le_trans h (capB y)

private theorem column_sum_swap (A : List α) (B : List ζ) (f : α→ζ→Nat) :
    mass A (fun a => mass B (f a))=mass B (fun b => mass A (fun a => f a b)) := by
  induction A with
  | nil =>
    change 0=mass B (fun _ => 0)
    rw [mass_const,Nat.zero_mul]
  | cons a A ih =>
    change mass B (f a)+mass A (fun a => mass B (f a))=
      mass B (fun b => f a b+mass A (fun a => f a b))
    rw [mass_add,ih]

/-- Sum over all neighboring blocks without counting the same damaged
host edge twice in the row. -/
theorem missing_row_cap (H damage : Graph (m+1+p)) (i : Fin Z.l)
    (partners : List (Fin Z.l)) (nd : partners.Nodup) (cap : Nat)
    (source : ∀ j∈partners,∀ x y,¬Z.pairAvailable H i j x y→
      damage.Adj ((Z.regLoc i).toFun x) ((Z.regLoc j).toFun y))
    (degree : ∀ x,damage.degree ((Z.regLoc i).toFun x)≤cap) :
    mass partners (fun j => missingMass (Z.pairAvailable H i j))≤width n R*cap := by
  classical
  let broken (j : Fin Z.l) (x : Fin (width n R)) := forbiddenColors (Z.pairAvailable H i j) x
  let damagedAt (x : Fin (width n R)) := partners.flatMap (fun j => (broken j x).map (Z.regLoc j).toFun)
  have perVertex (x : Fin (width n R)) : (damagedAt x).length≤cap := by
    have single (j : Fin Z.l) :
        ((broken j x).map (Z.regLoc j).toFun).Nodup := List.pairwise_map.mpr
      (((List.nodup_finRange _).filter _).imp (fun ne eq => ne ((Z.regLoc j).injective eq)))
    have one : (damagedAt x).Nodup := by
      apply List.pairwise_flatMap.mpr
      refine ⟨fun j _ => single j,?_⟩
      apply nd.imp
      intro j k ne a am b bm eq
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp am
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp bm
      exact ne (Z.reg_addr_pairwise eq)
    have dest (y : Fin (m+1+p)) (ym : y∈damagedAt x) :
        damage.Adj ((Z.regLoc i).toFun x) y := by
      obtain ⟨j,jm,a⟩ := List.mem_flatMap.mp ym
      obtain ⟨z,zz,rfl⟩ := List.mem_map.mp a
      exact source j jm _ _ ((forbidden_color_mem _).mp zz)
    exact Nat.le_trans (adjacent_label_count damage _ _ one dest) (degree x)
  have bill (j : Fin Z.l) : missingMass (Z.pairAvailable H i j)=
      mass (List.finRange (width n R)) (fun x => (broken j x).length) :=
    (missing_transpose (Z.pairAvailable H i j)).symm
  rw [show (fun j => missingMass (Z.pairAvailable H i j))=
    (fun j => mass (List.finRange (width n R)) (fun x => (broken j x).length)) from funext bill]
  rw [column_sum_swap]
  have atLabel (x : Fin (width n R)) : mass partners (fun j => (broken j x).length)=(damagedAt x).length := by
    unfold damagedAt mass
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left (fun j _ => (List.length_map _).symm)
  rw [show (fun x => mass partners (fun j => (broken j x).length))=
    (fun x => (damagedAt x).length) from funext atLabel]
  have h := DegreeLedger.sum_map_le (List.finRange (width n R)) _ _ (fun x _ => perVertex x)
  change mass (List.finRange (width n R)) (fun x => (damagedAt x).length)≤
    mass (List.finRange (width n R)) (fun _ => cap) at h
  rwa [mass_const,List.length_finRange,Nat.mul_comm cap] at h

end BHPT.SmallCore.Regular.Layout
