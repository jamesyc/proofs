module
public import BHPT.TerminalPhysicalDelta

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {v g : Nat}

theorem complete_degree_literal (y : Fin v) : (Edge.graphComplete v).degree y=v-1 := by
  classical
  rw [←host_neighbors_degree]
  have eq : hostNeighbors (Edge.graphComplete v) y=(List.finRange v).filter (fun z => decide (y≠z)) := by
    unfold hostNeighbors
    apply congrArg ((List.finRange v).filter ·)
    funext z
    by_cases h : y=z
    · rw [decide_eq_false (fun a : (Edge.graphComplete v).Adj y z=>Graph.adj_ne a h)]
      exact (decide_eq_false (not_not_intro h)).symm
    · have m : (Edge.graphComplete v).Adj y z :=
        physical_address_adj _ _ _ h (Edge.mem_complete _)
      rw [decide_eq_true m,decide_eq_true h]
  rw [eq]
  have invol (z : Fin v) : (!decide (y=z))=decide (y≠z) := by
    by_cases h : y=z <;> simp [h]
  have p := (List.filter_append_perm (fun z : Fin v => decide (y=z)) (List.finRange v)).length_eq
  rw [List.length_append,List.length_finRange] at p
  have i : (List.finRange v).filter (fun z => decide (y=z))=[y] := by
    have k : ((List.finRange v).filter (fun z => decide (y=z))).Perm [y] := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      intro z
      simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_singleton]
      exact Eq.comm
    exact List.perm_singleton.mp k
  simp only [i,List.length_singleton,invol] at p
  omega

end BHPT.TerminalMoments

namespace BHPT.Leaf
open Binary Coins Nibble TerminalMoments AtomPrep.PinMerge
variable {v g : Nat} {F : Family g}

/-- The spent graph counts the same physical addresses used by the
actual original partial embeddings, never just the vertex occupancy. -/
def spentGraph (L : Frames F v) : Graph v :=
  ⟨(Edge.complete v).filter (fun e=>decide (e.val∈oldNames L)),(Edge.graphComplete v).nodup.filter _⟩

theorem spent_residual_degree (L : Frames F v) (y : Fin v) :
    (spentGraph L).degree y+(paidResidual L).degree y=v-1 := by
  let s (e : Edge v) := decide (e.val∈oldNames L)
  let a (e : Edge v) := decide (y=e.low ∨ y=e.high)
  let L₀ := (Edge.complete v).filter a
  have p := (List.filter_append_perm s L₀).length_eq
  have e : (fun b => !s b)=(fun b : Edge v=>decide (b.val∉oldNames L)) := by
    funext b
    by_cases h : b.val∈oldNames L <;> simp [s,h]
  rw [List.length_append,e] at p
  have eq (b : Edge v→Bool) :
      ((Edge.complete v).filter b).filter a=((Edge.complete v).filter a).filter b := by
    rw [List.filter_filter,List.filter_filter]
    apply congrArg ((Edge.complete v).filter ·)
    funext x
    exact Bool.and_comm ..
  unfold spentGraph paidResidual Graph.degree
  change (((Edge.complete v).filter s).filter a).length+
    (((Edge.complete v).filter (fun b=>decide (b.val∉oldNames L))).filter a).length=v-1
  rw [eq s,eq _]
  exact p.trans (complete_degree_literal y)

/-- Feed genuine measured lower receipts at one host into the
structural residual upper; the two measures need not have been
independently produced. -/
theorem residual_upper_from_measured_rows (L : Frames F v) (R₀ : Graph v) (y : Fin v)
    (spent terminal one gap : Rat) (S : Nat)
    (ma : spent-one≤((spentGraph L).degree y:Rat))
    (mb : terminal-gap≤(R₀.degree y:Rat))
    (stock : ((v-1:Nat):Rat)≤spent+terminal)
    (budget : one+gap≤(S:Rat)) :
    (paidResidual L).degree y≤R₀.degree y+S := by
  have q := congrArg (fun a : Nat=>(a:Rat)) (spent_residual_degree L y)
  simp only [Rat.natCast_add] at q
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add]
  grind

end BHPT.Leaf
