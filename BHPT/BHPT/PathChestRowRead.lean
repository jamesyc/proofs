module
public import BHPT.PathChestBook

@[expose] public section

/-! Exact evaluation of a tracked directed-edge row, retaining
arbitrary additional triangle marks rather than just its mass. -/
namespace BHPT.PathCase.Engine.Round.Book
open Nibble Linear
variable {b : Nat} (B : Book b)

theorem in_row (q : Fin B.resources) (j : Fin B.bids) :
    j ∈ tracked (initial B.net) q ↔ q ∈ B.net.support j := by
  simp [tracked,markedPositions,touching,initial,List.all_eq_true,List.any_eq_true]

def legs (c : Role) (x y : Fin b) :=
  B.M.filter fun z => decide (0 < B.pay (rotate c x y z))

theorem legs_mem (c : Role) (x y z : Fin b) :
    z ∈ B.legs c x y ↔ z ∈ B.M ∧ 0 < B.pay (rotate c x y z) := by
  simp [legs]

theorem row_labels (c : Role) {x y : Fin b} (hx : x ∈ B.M) (hy : y ∈ B.M) :
    ((tracked (initial B.net) (B.stamp (c,x,y))).map B.proposal).Perm
      ((B.legs c x y).map (rotate c x y)) := by
  have hn := (List.nodup_finRange B.bids).filter
    (touching (initial B.net) [B.stamp (c,x,y)])
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
  · exact nodup_key hn (fun _ _ _ _ eq => B.proposal_inj eq)
  · exact nodup_key (B.simple.filter _) (fun _ _ _ _ eq => rotate_inj eq)
  intro d
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have eq := rotate_ref ((B.locate i (c,x,y)).mp ((B.in_row _ i).mp hi))
    have a := (B.offer_iff _).mp (B.live i)
    refine List.mem_map.mpr ⟨corner (B.proposal i) c.prev,?_,eq⟩
    rw [B.legs_mem,eq]
    exact ⟨coordinate a.1 _,a.2⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have k := (B.legs_mem _ _ _ _).mp hz
    have mem := (B.offer_iff _).mpr ⟨(cells_iff _).mpr ⟨hx,hy,k.1⟩,k.2⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
    change B.proposal j = _ at hj
    refine List.mem_map.mpr ⟨j,?_,hj⟩
    rw [B.in_row,B.locate,hj]
    exact ref_rotate _ _ _ _

theorem marked_row (c : Role) {x y : Fin b} (hx : x ∈ B.M) (hy : y ∈ B.M)
    (f : Trio b → Rat) :
    rowStock (initial B.net) (B.stamp (c,x,y))
        (fun i => B.price i*f (B.proposal i)) =
      total B.M (fun z => B.pay (rotate c x y z)*f (rotate c x y z)) := by
  have eq := rat_sum_perm (B.row_labels c hx hy) (fun d => B.pay d*f d)
  simp only [List.map_map,Function.comp_def] at eq
  apply eq.trans
  change total (B.legs c x y) _ = _
  rw [legs,total_filter]
  refine total_eq ?_
  intro z hz
  simp only [decide_eq_true_eq]
  have a := B.positive _ ((cells_iff c).mpr ⟨hx,hy,hz⟩)
  by_cases h : 0 < B.pay (rotate c x y z)
  · rw [ite_eq_left h]
  · have e : B.pay (rotate c x y z) = 0 := by grind
    rw [ite_eq_right h,e,Rat.zero_mul]

theorem row (c : Role) {x y : Fin b} (hx : x ∈ B.M) (hy : y ∈ B.M) :
    rowStock (initial B.net) (B.stamp (c,x,y)) B.price =
      total B.M (fun z => B.pay (rotate c x y z)) := by
  simpa only [Rat.mul_one] using B.marked_row c hx hy (fun _ => 1)

theorem bounded (cap : ∀ c, ∀ x ∈ B.M, ∀ y ∈ B.M,
    total B.M (fun z => B.pay (rotate c x y z)) ≤ 1)
    (s : Fin B.resources) : rowStock (initial B.net) s B.price ≤ 1 := by
  by_cases h : ∃ i, s ∈ B.net.support i
  · obtain ⟨i,e⟩ := h
    obtain ⟨⟨c,x,y⟩,he,rfl⟩ := List.mem_map.mp e
    have m := board_mem.mp (refs_subset (((B.offer_iff _).mp (B.live i)).1) he)
    rw [B.row c m.1 m.2]
    exact cap c x m.1 y m.2
  · have e : tracked (initial B.net) s = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact h ⟨j,(B.in_row _ _).mp hj⟩
    rw [rowStock,e]
    exact show (0:Rat) ≤ 1 by decide

end BHPT.PathCase.Engine.Round.Book
