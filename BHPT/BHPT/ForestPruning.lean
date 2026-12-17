module
public import BHPT.ForestRoutes

@[expose] public section

namespace BHPT.AtomPrep
namespace ForestRoutes

variable {α : Type} [DecidableEq α]

private theorem outer_mem (R : ForestRoutes α) {U : List α} {p x : α} :
    x∈(U.filter fun y => decide (p∉R.route y)) ↔ x∈U ∧ p∉R.route x := by simp

omit [DecidableEq α] in
private theorem list_split (U : List α) (f : α→Prop) [∀ x,Decidable (f x)] :
    (U.filter fun x => decide (f x)).length+
    (U.filter fun x => decide (¬f x)).length=U.length := by
  have e : (fun x => decide (¬f x))=(fun x => !(decide (f x))) := by
    funext x
    by_cases h : f x <;> simp [h]
  rw [e]
  exact filter_split_count U (fun x => decide (f x))

private theorem child_live (R : ForestRoutes α) {U : List α} {p x : α} {B : List α}
    (b : B∈R.childBlocks U p) (hx : x∈B) :
    x∈U ∧ p∈R.route x ∧ x≠p := by
  obtain ⟨u,_,h,rfl⟩ := R.mem_child_block.mp b
  obtain ⟨xu,xd⟩ := R.mem_desc.mp hx
  exact ⟨xu,R.parent_of_child h xd,fun e => R.cut_not_in_child h (e ▸ xd)⟩

private def small_pruning (R : ForestRoutes α) (U : List α) (K : Nat) (h : U.length≤K) :
    R.Pruning U K where
  marks := []
  blocks := [U]
  marks_nodup := by simp
  marks_in := by simp
  charge := by simp
  mark_large := by simp
  small B mb := by simpa only [List.mem_singleton.mp mb] using h
  live B hb x hx := ⟨(List.mem_singleton.mp hb) ▸ hx,by simp⟩
  cover _ hx _ := ⟨U,by simp,hx⟩
  disjoint A ha B hb _ _ _ := (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
  edge _ hx _ hy _ _ _ := ⟨U,by simp,hx,hy⟩

private def extend_pruning (R : ForestRoutes α) (U : List α) (p : α) (K : Nat)
    (hp : p∈U) (cl : R.Closed U) (large : K<(R.Desc U p).length)
    (deep : ∀ u∈U,(R.route p).length<(R.route u).length→(R.Desc U u).length≤K)
    (Q : R.Pruning (U.filter fun x => decide (p∉R.route x)) K) :
    R.Pruning U K where
  marks := p::Q.marks
  blocks := R.childBlocks U p ++ Q.blocks
  marks_nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun hm => (R.outer_mem.mp (Q.marks_in hm)).2 (R.self_mem p),Q.marks_nodup⟩
  marks_in := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp
    · exact (R.outer_mem.mp (Q.marks_in hx)).1
  charge := by
    have split := list_split U (fun x => p∈R.route x)
    change (R.Desc U p).length+(U.filter fun x => decide (p∉R.route x)).length=U.length at split
    rw [List.length_cons,Nat.mul_succ]
    have h := Q.charge
    omega
  mark_large := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact large
    · have d := Q.mark_large x hx
      have sub : List.Sublist (R.Desc (U.filter (fun x => decide (p∉R.route x))) x) (R.Desc U x) :=
        List.filter_sublist.filter _
      exact Nat.lt_of_lt_of_le d sub.length_le
  small B h := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨u,hu,eu,rfl⟩ := R.mem_child_block.mp h
      exact deep u hu (by rw [eu]; simp)
    · exact Q.small B h
  live B h x hx := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨l,d,neq⟩ := R.child_live h hx
      exact ⟨l,fun a => (List.mem_cons.mp a).elim neq (fun hm => (R.outer_mem.mp (Q.marks_in hm)).2 d)⟩
    · obtain ⟨xV,xQ⟩ := Q.live B h x hx
      obtain ⟨xu,xo⟩ := R.outer_mem.mp xV
      exact ⟨xu,fun a => (List.mem_cons.mp a).elim (fun e => xo (e ▸ R.self_mem p)) xQ⟩
  cover x hx hm := by
    have xn : x≠p := fun e => hm (List.mem_cons.mpr (.inl e))
    have xq : x∉Q.marks := fun h => hm (List.mem_cons_of_mem _ h)
    by_cases inside : p∈R.route x
    · obtain ⟨B,hB,xb⟩ := R.child_cover cl hx inside xn
      exact ⟨B,List.mem_append_left _ hB,xb⟩
    · obtain ⟨B,hB,xb⟩ := Q.cover x (R.outer_mem.mpr ⟨hx,inside⟩) xq
      exact ⟨B,List.mem_append_right _ hB,xb⟩
  disjoint A ha B hb x xa xb := by
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
    · exact R.child_blocks_disjoint ha hb xa xb
    · exact False.elim ((R.outer_mem.mp (Q.live B hb x xb).1).2 (R.child_live ha xa).2.1)
    · exact False.elim ((R.outer_mem.mp (Q.live A ha x xa).1).2 (R.child_live hb xb).2.1)
    · exact Q.disjoint A ha B hb x xa xb
  edge x hx y hy xm ym e := by
    have nx : x≠p := fun h => xm (List.mem_cons.mpr (.inl h))
    have ny : y≠p := fun h => ym (List.mem_cons.mpr (.inl h))
    have side := R.link_desc e nx ny
    by_cases xi : p∈R.route x
    · obtain ⟨B,hB,xb,yb⟩ := R.child_edge cl hx hy xi nx ny e
      exact ⟨B,List.mem_append_left _ hB,xb,yb⟩
    · obtain ⟨B,hB,xb,yb⟩ := Q.edge x (R.outer_mem.mpr ⟨hx,xi⟩) y
        (R.outer_mem.mpr ⟨hy,fun yd => xi (side.mpr yd)⟩)
        (fun xq => xm (List.mem_cons_of_mem _ xq)) (fun yq => ym (List.mem_cons_of_mem _ yq)) e
      exact ⟨B,List.mem_append_right _ hB,xb,yb⟩

/-- Deepest oversized descendant list, remove it from the live
calculation and keep its child blocks. Each new mark pays K+1 distinct
vertices; the list charge is exact, not asymptotic. -/
theorem pruning_exists (R : ForestRoutes α) (K : Nat) (r : α) (U : List α)
    (cl : R.Closed U) (root : ∀ x∈U,r∈R.route x) : Nonempty (R.Pruning U K) := by
  suffices claim : ∀ (b : Nat) (W : List α),W.length≤b→R.Closed W→
      (∀ x∈W,r∈R.route x)→Nonempty (R.Pruning W K) from claim U.length U (Nat.le_refl _) cl root
  intro b
  induction b with
  | zero =>
    intro W len _ _
    exact ⟨small_pruning R W K (by omega)⟩
  | succ b ih =>
    intro W len cl root
    by_cases small : W.length≤K
    · exact ⟨small_pruning R W K small⟩
    · let H := W.filter (fun p => decide (K<(R.Desc W p).length))
      have pos : 0<W.length := by omega
      have rr : r∈W := cl _ (List.getElem_mem (n := 0) pos) _ (root _ (List.getElem_mem (n := 0) pos))
      have full : R.Desc W r=W := List.filter_eq_self.mpr (fun x hx => decide_eq_true (root x hx))
      have rH : r∈H := by
        apply List.mem_filter.mpr
        exact ⟨rr,decide_eq_true (by rw [full]; omega)⟩
      obtain ⟨p,hp,hmax⟩ := max_on_nonempty H (fun x => (R.route x).length)
        (fun e => by rw [e] at rH; cases rH)
      obtain ⟨hpW, oversized'⟩ := List.mem_filter.mp hp
      have oversized := of_decide_eq_true oversized'
      have deep (u : α) (hu : u∈W) (h : (R.route p).length<(R.route u).length) :
          (R.Desc W u).length≤K := by
        apply Classical.byContradiction
        intro hnot
        have lt : K<(R.Desc W u).length := by omega
        have uH : u∈H := List.mem_filter.mpr ⟨hu,decide_eq_true lt⟩
        exact (Nat.not_lt_of_ge (hmax _ uH)) h
      let V := W.filter (fun x => decide (p∉R.route x))
      have eq := list_split W (fun x => p∈R.route x)
      change (R.Desc W p).length+V.length=W.length at eq
      have smaller : V.length≤b := by omega
      obtain ⟨Q⟩ := ih V smaller (R.outer_closed cl _) (fun x hx => root x (R.outer_mem.mp hx).1)
      exact ⟨extend_pruning R W p K hpW cl oversized deep Q⟩

/-- A vertex with no child in the active rooted component is never
marked when K is positive. This is an output of the construction, not
an assumption about formal separators. -/
theorem unmarked_childless (R : ForestRoutes α) {U : List α} {K : Nat}
    (P : R.Pruning U K) (uniq : U.Nodup) (cl : R.Closed U) (K1 : 1≤K) (x : α)
    (none : ∀ y∈U,R.route y≠R.route x++[y]) : x∉P.marks := by
  intro hx
  have big := P.mark_large x hx
  have sub : R.Desc U x ⊆ [x] := by
    intro y hy
    obtain ⟨live,h⟩ := R.mem_desc.mp hy
    by_cases e : y=x
    · exact List.mem_singleton.mpr e
    · obtain ⟨u,eq,uy⟩ := R.first_child h e
      exact False.elim (none u (cl y live u uy) eq)
  have s := List.Nodup.length_le_of_subset (uniq.filter _) sub
  change (R.Desc U x).length≤1 at s
  omega

end ForestRoutes
end BHPT.AtomPrep
