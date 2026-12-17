module
public import BHPT.SmallCoreCourtTickets
public import BHPT.SmallCoreTerminalPriorInvoice

@[expose] public section

namespace BHPT.SmallCore.Regular.LeafGroup
open MultiLeaf
variable {F : Family g} {w : Nat} (b : LeafGroup F w)

theorem pending_and_old : b.old.length+b.tails.length=b.tree.size := by
  have eq := old_and_tape_total (frames [b])
  have count := congrArg List.length (tip_names [b])
  rw [List.length_map,List.length_finRange] at count
  rw [old_exact,List.length_map,count] at eq
  have sum : totalEdges (family [b])=b.tree.size := by
    change (List.ofFn (n:=1) (fun i => (([b].get i).tree).size)).sum=b.tree.size
    rw [List.ofFn_succ]
    simp
  rw [sum] at eq
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using eq

theorem seed_count (nd : b.frame.live.Nodup) : b.old.length+1=b.frame.live.length := by
  have q := b.layout_count nd
  rw [poses,List.length_map] at q
  have pay := b.pending_and_old
  omega

theorem two_tails {x y : Fin w} (ne : x≠y) :
    (b.atTail x).length+(b.atTail y).length≤b.tails.length := by
  have count : (b.atTail y).length≤(b.tails.filter (fun u => !decide (u=x))).length := by
    have eq : b.atTail y=(b.tails.filter (fun u => !decide (u=x))).filter
        (fun u => decide (u=y)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro u _
      by_cases e : u=y
      · simp [e,Ne.symm ne]
      simp [e]
    rw [eq]
    exact List.length_filter_le _ _
  have split := (List.filter_append_perm (fun u => decide (u=x)) b.tails).length_eq
  rw [List.length_append] at split
  exact Nat.le_trans (Nat.add_le_add_left count _) (Nat.le_of_eq split)

theorem atTail_none {x : Fin w} (no : x∉b.tails) : b.atTail x=[] := by
  apply List.filter_eq_nil_iff.mpr
  exact fun _ m e => no ((of_decide_eq_true e) ▸ m)

theorem atTail_sum (L : List (Fin w)) (nd : L.Nodup) :
    mass L (fun y => (b.atTail y).length)≤b.tails.length := by
  change mass L (fun y => (bucket b.tails id y).length)≤_
  rw [mass_bucket L nd]
  exact List.length_filter_le _ _

end BHPT.SmallCore.Regular.LeafGroup
