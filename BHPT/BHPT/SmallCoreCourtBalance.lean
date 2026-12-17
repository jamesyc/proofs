module
public import BHPT.SmallCoreSpecialGiantList

@[expose] public section

namespace BHPT.SmallCore.Regular.LeafGroup
open MultiLeaf
variable {F : Family g} {w : Nat} (b : LeafGroup F w)

theorem layout_count (nd : b.frame.live.Nodup) :
    b.poses.length + b.tails.length = b.tree.size+1 := by
  have part : (b.frame.live++b.frame.pending).Perm (List.finRange b.tree.order) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨nd,b.frame.pendingND,fun x h y m e => b.frame.separate _ h (e.symm ▸ m)⟩)
      (List.nodup_finRange _)).mpr
    exact fun x => ⟨fun _ => List.mem_finRange _,fun _ => List.mem_append.mpr (b.frame.cover x)⟩
  simpa only [poses,tails,List.length_map,List.length_append,List.length_finRange,
    Tree.order_eq_size_add_one] using part.length_eq

theorem poses_nd (nd : b.frame.live.Nodup) : b.poses.Nodup :=
  List.pairwise_map.mpr (nd.imp_of_mem (fun hx hy ne eq =>
    ne (b.frame.placed.injectiveOn hx hy eq)))

theorem old_contact {x y : Fin w} (h : Orientation.name (x,y)∈b.old.map Subtype.val) :
    x∈b.poses ∧ y∈b.poses := by
  rw [old,PartialEmbedding.seed_exposed] at h
  obtain ⟨d,dm,e⟩ := List.mem_map.mp h
  obtain ⟨_,l,u⟩ := (b.tree.graph.mem_induce _ _).mp dm
  rcases Leaf.sorted_name_inj e with ⟨a,c⟩|⟨a,c⟩
  · exact ⟨List.mem_map.mpr ⟨_,l,a⟩,List.mem_map.mpr ⟨_,u,c⟩⟩
  · exact ⟨List.mem_map.mpr ⟨_,u,c⟩,List.mem_map.mpr ⟨_,l,a⟩⟩

theorem tails_live : b.tails ⊆ b.poses := by
  intro y ym
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
  exact List.mem_map.mpr ⟨_,b.frame.parentLive _ um,rfl⟩

end BHPT.SmallCore.Regular.LeafGroup

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}


namespace Crown
variable (c : Z.Crown spare)

abbrev secondary := c.group.poses.filter (fun y => decide (y∈Z.donorLabels))

theorem planted_here : c.center∈primaryLabels F m p D :=
  List.mem_map.mpr ⟨c.key,c.used,rfl⟩

theorem primary_unique {x : Fin (m+1)} (xm : x∈excluded F m D)
    (hit : activeHost p x∈c.group.poses) : c.key=x := by
  have primary : activeHost p x∈primaryLabels F m p D := List.mem_map.mpr ⟨x,xm,rfl⟩
  rcases c.region _ hit with a|b|d
  · exact Fin.ext (congrArg (fun u : Fin (m+1+p) => u.val) a.symm)
  · exact False.elim ((Hall.mem_without.mp (Z.donor_sub_outer b)).2 primary)
  · exact False.elim (Z.reg_off_fringe d (Z.primary_sub_fringe primary))

theorem account :
    (c.group.atTail c.center).length+c.bans.length+c.secondary.length ≤ (F c.guest).size := by
  have nd := c.group.poses_nd c.liveND
  have all : (c.bans++c.secondary++[c.center]).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd.filter _,nd.filter _,?_⟩,
      by simp,?_⟩
    · rintro a ha b hb rfl
      exact Z.reg_off_fringe (of_decide_eq_true (List.mem_filter.mp ha).2)
        (Hall.mem_without.mp (Z.donor_sub_outer (of_decide_eq_true (List.mem_filter.mp hb).2))).1
    · rintro a ha b hb rfl
      obtain rfl := List.mem_singleton.mp hb
      rcases List.mem_append.mp ha with r|d
      · exact Z.reg_off_fringe (of_decide_eq_true (List.mem_filter.mp r).2)
          (Z.primary_sub_fringe c.planted_here)
      · exact (Hall.mem_without.mp
          (Z.donor_sub_outer (of_decide_eq_true (List.mem_filter.mp d).2))).2 c.planted_here
  have sub : c.bans++c.secondary++[c.center] ⊆ c.group.poses := by
    intro x xm
    rcases List.mem_append.mp xm with a|a
    · exact (List.mem_append.mp a).elim (fun h => (List.mem_filter.mp h).1)
        (fun h => (List.mem_filter.mp h).1)
    · exact (List.mem_singleton.mp a).symm ▸ c.planted
  have h := all.length_le_of_subset sub
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  have count := c.group.layout_count c.liveND
  have t : (c.group.atTail c.center).length≤c.group.tails.length := List.length_filter_le _ _
  rw [←c.eq]
  change _≤c.group.tree.size
  omega
end Crown


structure Court (Z : Layout G F D n R δ β p qual) (spare : Nat) where
  seats : List (Z.Crown spare)
  sides : List (LeafGroup F (m+1+p))
  nd : (seats.map Crown.guest).Nodup
  stock : ∀ x∈excluded F m D,∃ c∈seats,c.key=x ∧ c.rich
  sep : seats.Pairwise Crown.Compatible
  off : ∀ b∈sides,∀ y∈b.poses,y∉primaryLabels F m p D

namespace Court
variable (V : Z.Court spare)

abbrev groups := V.seats.map Crown.group++V.sides
abbrev frames := LeafGroup.frames V.groups
abbrev batch (x : Fin (m+1)) := V.seats.filter (fun c => decide (c.key=x))
def skips (x : Fin (m+1)) :=
  Z.donorLabels.filter (fun y => decide (y∈(V.batch x).flatMap Crown.secondary))

theorem skips_donor (x : Fin (m+1)) : V.skips x⊆Z.donorLabels := fun _ h => (List.mem_filter.mp h).1

theorem skips_distinct (x : Fin (m+1)) : (V.skips x).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp
    (Z.exceptional_palette_partition.nodup_iff.mpr Z.fringe_nodup)).2.1).1.filter _

theorem batch_names (x : Fin (m+1)) :
    ((V.batch x).map Crown.guest).Nodup ∧ (V.batch x).map Crown.guest ⊆ originalBin F m x := by
  refine ⟨List.pairwise_map.mpr ((List.pairwise_map.mp V.nd).filter _),?_⟩
  intro i im
  obtain ⟨c,cm,rfl⟩ := List.mem_map.mp im
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp cm).2⟩

theorem batch_width (input : SortedInput F n m) (x : Fin (m+1)) :
    (V.batch x).length ≤ 4 := by
  obtain ⟨nd,sub⟩ := V.batch_names x
  exact Nat.le_trans (by simpa using nd.length_le_of_subset sub :
    (V.batch x).length ≤ (originalBin F m x).length) (input.four _)

theorem ban_cap (input : SortedInput F n m) (x : Fin (m+1)) :
    ((V.batch x).flatMap Crown.bans).length ≤ 8*spare := by
  rw [List.length_flatMap]
  have h := DegreeLedger.sum_map_le (V.batch x) (fun c => c.bans.length) (fun _ => 2*spare)
    (fun c _ => c.few)
  apply Nat.le_trans h
  change mass _ _≤_
  rw [mass_const]
  have p := Nat.mul_le_mul_left (2*spare) (V.batch_width input x)
  omega

theorem balance (x : Fin (m+1)) :
    mass (V.batch x) (fun c => (c.group.atTail c.center).length) +
      ((V.batch x).flatMap Crown.bans).length + (V.skips x).length ≤ load F m x := by
  obtain ⟨nd,sub⟩ := V.batch_names x
  have cover := Hall.perm_without (L:=originalBin F m x)
    ((List.nodup_finRange _).filter _) nd sub
  have inside := (cover.map (Regular.sizes F)).sum_nat
  rw [List.map_append,List.sum_append] at inside
  have eq : mass (originalBin F m x) (Regular.sizes F)=load F m x := by
    unfold mass originalBin
    rw [DegreeLedger.sum_filter_as_weight]
    simp only [decide_eq_true_eq,binLoad,Series,List.finRange,List.map_ofFn,Function.comp_def]
  have subtotal : mass (V.batch x) (fun c => (F c.guest).size)≤load F m x := by
    rw [←eq]
    apply Nat.le_trans (Nat.le_add_right _ _)
    rw [List.map_map] at inside
    exact Nat.le_of_eq inside
  have sk := (V.skips_distinct x).length_le_of_subset
    (show V.skips x⊆(V.batch x).flatMap Crown.secondary from
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  apply Nat.le_trans (Nat.add_le_add_left sk _)
  rw [List.length_flatMap,List.length_flatMap]
  change mass _ _ + mass _ (fun c : Z.Crown spare => c.bans.length) +
      mass _ (fun c : Z.Crown spare => c.secondary.length) ≤ _
  rw [←mass_add,←mass_add]
  exact Nat.le_trans (DegreeLedger.sum_map_le _ _ _ (fun c _ => c.account)) subtotal

end Court

end BHPT.SmallCore.Regular.Layout
