module
public import BHPT.SmallCoreCourtBalance

@[expose] public section

namespace BHPT.SmallCore.Regular.LeafGroup
open MultiLeaf
variable {F : Family g} {w : Nat} (L : List (LeafGroup F w))

theorem tip_names :
    (List.finRange (tape (frames L)).length).map (tailOf (frames L))=L.flatMap tails := by
  let P := frames L
  let name := fun x : Site (family L) => (P x.1).placed.image ((P x.1).parent x.2)
  have eq : (List.finRange (tape P).length).map (atCopy P)=tape P := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [atCopy]
  have e : ((List.finRange (tape P).length).map (atCopy P)).map name =
      (List.finRange (tape P).length).map (tailOf P) := List.map_map
  rw [←e,eq]
  unfold tape
  rw [List.map_flatMap,←flatten_rows tails L]
  simp only [List.map_map]
  rfl

theorem ticket_count (x : Fin w) :
    (pendingAt (frames L) [] x).length=mass L (fun c => (c.atTail x).length) := by
  have h := congrArg (List.filter (fun y => decide (y=x))) (tip_names L)
  rw [List.filter_map,List.filter_flatMap] at h
  have q := congrArg List.length h
  rw [List.length_map,List.length_flatMap] at q
  simpa [pendingAt,mass,atTail,Function.comp_def,List.filter_eq_self] using q

theorem tail_list (i : Fin (tape (frames L)).length) :
    tailOf (frames L) i ∈ (L.get ((copies (frames L)).left i)).tails :=
  List.mem_map.mpr ⟨_,atCopy_pending (frames L) i,rfl⟩

theorem guest_cap (tickets : List (Fin (tape (frames L)).length)) (nd : tickets.Nodup)
    (i : Fin L.length) :
    (bucket tickets (copies (frames L)).left i).length ≤ (L.get i).frame.pending.length := by
  let P := frames L
  let target : List (Site (family L)) := (P i).pending.map (fun x => ⟨i,x⟩)
  let S := bucket tickets (copies P).left i
  have im : (S.map (atCopy P)).Nodup :=
    List.pairwise_map.mpr ((nd.filter _).imp (fun ne eq => ne (atCopy_injective _ eq)))
  have sub : S.map (atCopy P) ⊆ target := by
    intro a am
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp am
    have eq : (atCopy P e).1=i := of_decide_eq_true (List.mem_filter.mp em).2
    subst i
    exact List.mem_map.mpr ⟨_,atCopy_pending _ e,rfl⟩
  have q := im.length_le_of_subset sub
  rw [List.length_map,show target.length=(P i).pending.length from List.length_map _] at q
  exact q

end BHPT.SmallCore.Regular.LeafGroup

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}


namespace Court
variable (V : Z.Court spare)

theorem stock_count {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (pendingAt V.frames [] (activeHost p x)).length=
      mass (V.batch x) (fun c => (c.group.atTail c.center).length) := by
  rw [frames,LeafGroup.ticket_count,groups,mass,List.map_append,List.sum_append,List.map_map]
  have nil : (V.sides.map (fun b => (b.atTail (activeHost p x)).length)).sum=0 := by
    have h : V.sides.map (fun b => (b.atTail (activeHost p x)).length) =
        V.sides.map (fun _ => 0) := by
      apply List.map_congr_left
      intro b bm
      have no : b.atTail (activeHost p x)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro u um e
        obtain rfl := of_decide_eq_true e
        exact V.off b bm _ (b.tails_live um) (List.mem_map.mpr ⟨x,xm,rfl⟩)
      rw [no]; rfl
    rw [h]
    change mass _ _=0
    rw [mass_const,Nat.zero_mul]
  rw [nil,Nat.add_zero,mass,batch,DegreeLedger.sum_filter_as_weight]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply,decide_eq_true_eq]
  by_cases eq : c.key=x
  · rw [ite_eq_left eq,Crown.center,eq]
  · rw [ite_eq_right eq]
    have no : c.group.atTail (activeHost p x)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro u um e
      obtain rfl := of_decide_eq_true e
      exact eq (c.primary_unique xm (c.group.tails_live um))
    rw [no]; rfl

theorem enough {x : Fin (m+1)} (xm : x∈excluded F m D) :
    n ≤ 10*(pendingAt V.frames [] (activeHost p x)).length := by
  rw [V.stock_count xm]
  obtain ⟨c,cm,k,h⟩ := V.stock _ xm
  have mem : c∈V.batch x := List.mem_filter.mpr ⟨cm,decide_eq_true k⟩
  have single {α : Type} (L : List α) (f : α→Nat) (x : α) (m : x∈L) : f x≤mass L f := by
    induction L with
    | nil => contradiction
    | cons a l ih =>
      change f x≤f a+mass l f
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (single _ (fun c => (c.group.atTail c.center).length) c mem))

theorem find {x : Fin (m+1)} (xm : x∈excluded F m D)
    (i : Fin V.groups.length) (hit : activeHost p x∈placedTargets V.frames i) :
    ∃ h : i.val<V.seats.length, (V.seats[i.val]).key=x ∧
      V.groups.get i=(V.seats[i.val]).group := by
  change activeHost p x∈(V.groups.get i).poses at hit
  by_cases h : i.val < (V.seats.map Crown.group).length
  · have top : i.val<V.seats.length := by simpa using h
    have e : V.groups.get i=(V.seats[i.val]).group := by
      change (V.seats.map Crown.group++V.sides)[i.val]=_
      rw [List.getElem_append_left h,List.getElem_map]
    rw [e] at hit
    exact ⟨top, (V.seats[i.val]).primary_unique xm hit,e⟩
  have h' := Nat.le_of_not_gt h
  have side : V.groups.get i∈V.sides := by
    change (V.seats.map Crown.group++V.sides)[i.val]∈_
    rw [List.getElem_append_right h']
    exact List.getElem_mem _
  exact False.elim (V.off _ side _ hit (List.mem_map.mpr ⟨x,xm,rfl⟩))

theorem pivot_entry {x : Fin (m+1)}
    (e : Fin (tape V.frames).length) (hit : tailOf V.frames e=activeHost p x) :
    activeHost p x∈placedTargets V.frames ((copies V.frames).left e) :=
  hit ▸ (V.groups.get ((copies V.frames).left e)).tails_live (LeafGroup.tail_list V.groups e)

theorem seat_disjoint {x : Fin (m+1)} (xm : x∈excluded F m D)
    {i j : Fin V.groups.length} (ne : i≠j)
    (ix : activeHost p x∈placedTargets V.frames i)
    (jx : activeHost p x∈placedTargets V.frames j) :
    ∀ y∈Z.regLabels,y∈placedTargets V.frames i→y∉placedTargets V.frames j := by
  obtain ⟨hi,a,gi⟩ := V.find xm _ ix
  obtain ⟨hj,b,gj⟩ := V.find xm _ jx
  intro y yr yi yj
  change y∈(V.groups.get i).poses at yi
  change y∈(V.groups.get j).poses at yj
  rw [gi] at yi
  rw [gj] at yj
  have pa : y∈V.seats[i.val].bans := List.mem_filter.mpr ⟨yi,decide_eq_true yr⟩
  have q : y∈V.seats[j.val].bans := List.mem_filter.mpr ⟨yj,decide_eq_true yr⟩
  have key := congrArg (activeHost p) (a.trans b.symm)
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with lt|gt
  · exact (List.pairwise_iff_getElem.mp V.sep _ _ hi hj lt) key y pa q
  · exact (List.pairwise_iff_getElem.mp V.sep _ _ hj hi gt) key.symm y q pa


theorem seat_limit {x : Fin (m+1)} (xm : x∈excluded F m D)
    (input : SortedInput F n m) (tickets : List (Fin (tape V.frames).length))
    (nd : tickets.Nodup) (i : Fin V.groups.length)
    (hit : activeHost p x∈placedTargets V.frames i) :
    (bucket tickets (copies V.frames).left i).length+
      headLoss Z.regLabels (placedTargets V.frames i) ≤ n := by
  obtain ⟨hi,_,gi⟩ := V.find xm _ hit
  have cap := LeafGroup.guest_cap V.groups tickets nd i
  apply Nat.le_trans (Nat.add_le_add_right cap _)
  change (V.groups.get i).frame.pending.length+headLoss Z.regLabels
      (V.groups.get i).poses ≤ n
  rw [gi]
  let c := V.seats[i.val]
  have eq := c.group.layout_count c.liveND
  rw [show c.group.tails.length=c.group.frame.pending.length from List.length_map _] at eq
  have h : c.bans.length<c.group.poses.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨c.center,c.planted,?_⟩
    simp only [decide_eq_true_eq]
    exact fun he => Z.reg_off_fringe he (Z.primary_sub_fringe c.planted_here)
  have small : c.group.tree.size≤n := by
    change c.tree.size≤n
    rw [c.eq]
    exact input.bounded _
  change c.group.frame.pending.length+c.bans.length≤n
  omega

end Court
end BHPT.SmallCore.Regular.Layout
