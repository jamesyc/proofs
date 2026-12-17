module
public import BHPT.SmallCoreGalvin
public import BHPT.LeafEdges

@[expose] public section

/-! Terminal leaf bills paid with the physical edges of an actual
oriented residual graph. Each pending leaf is an independently
identified copy, even if several share its parent and guest. -/
namespace BHPT.SmallCore
namespace BipartiteCopies

variable {m v p k : Nat}

/-- Left side = guest, right side = already realized physical tail.
The two properness clauses ensure both guest-label injectivity and
physical-edge uniqueness. -/
structure LeafBill (G : BipartiteCopies m v p) (H : Graph v)
    (allowed : Fin p→List (Fin v)) where
  head : Fin p→Fin v
  legal : ∀ e, head e∈allowed e
  adjacent : ∀ e, H.Adj (G.right e) (head e)
  new_guest_label : ∀ e f, G.left e=G.left f → head e=head f → e=f
  new_tail_edge : ∀ e f, G.right e=G.right f → head e=head f → e=f
  no_reverse : ∀ e f, G.right e=head f → G.right f=head e → False

namespace LeafBill
variable {G : BipartiteCopies m v p} {H : Graph v} {allowed : Fin p→List (Fin v)}
variable (B : LeafBill G H allowed)

def physical (e : Fin p) : Edge v :=
  Edge.ofDistinct (G.right e) (B.head e) (H.adj_ne (B.adjacent e))

def spent : List (Edge v) := (List.finRange p).map B.physical

theorem physical_injective {e f : Fin p} (eq : B.physical e=B.physical f) : e=f := by
  have pair := congrArg Subtype.val eq
  change (Edge.ofDistinct (G.right e) (B.head e) _).val =
    (Edge.ofDistinct (G.right f) (B.head f) _).val at pair
  rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct] at pair
  rcases Leaf.sorted_name_inj pair with ⟨parents,labels⟩ | ⟨one,two⟩
  · exact B.new_tail_edge e f parents labels
  · exact False.elim (B.no_reverse e f one two.symm)

theorem physical_mem (e : Fin p) : B.physical e∈H.edges :=
  Graph.mem_edge_of_adj (H.adj_ne (B.adjacent e)) (B.adjacent e)

theorem spent_nodup : B.spent.Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (B.physical_injective eq)))

theorem spent_sub : B.spent⊆H.edges := by
  intro ed he
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
  exact B.physical_mem e

@[simp] theorem spent_length : B.spent.length=p := by simp [spent]

/-- If the number of real copy demands equals the physical residual
size, no host edge can be omitted. -/
theorem exact_residual (size : p=H.edges.length) : B.spent.Perm H.edges := by
  apply (List.perm_ext_iff_of_nodup B.spent_nodup H.nodup).2
  intro e
  constructor
  · intro h
    exact B.spent_sub h
  · intro he
    apply Classical.byContradiction
    intro missing
    have strict : B.spent⊆H.edges.erase e := by
      intro g hg
      have ne : g≠e := by
        intro eq
        exact missing (eq ▸ hg)
      exact (List.mem_erase_of_ne ne).mpr (B.spent_sub hg)
    have count := B.spent_nodup.length_le_of_subset strict
    rw [spent_length,List.length_erase_of_mem he] at count
    have hp := List.length_pos_of_mem he
    omega

end LeafBill

/-- Actual legal directed lists yield an edge-disjoint leaf payment.
This only assumes oriented availability at edges in the specified
lists; no global bipartition of host labels is necessary. -/
theorem pay_leaves (G : BipartiteCopies m v p) (H : Graph v) (allowed : Fin p→List (Fin v))
    (degreeGuest : ∀ x,G.leftDegree x≤k) (degreeTail : ∀ y,G.rightDegree y≤k)
    (distinct : ∀ e,(allowed e).Nodup) (enough : ∀ e,k≤(allowed e).length)
    (direction : Fin v→Fin v→Prop) (oneWay : ∀ x y,direction x y → ¬direction y x)
    (safe : ∀ e c,c∈allowed e → H.Adj (G.right e) c ∧ direction (G.right e) c) :
    Nonempty (LeafBill G H allowed) := by
  obtain ⟨head,permit,guest,tail⟩ := G.galvin degreeGuest degreeTail allowed distinct enough
  refine ⟨⟨head,permit,fun e => (safe e _ (permit e)).1,guest,tail,?_⟩⟩
  intro e f one two
  apply oneWay (G.right e) (head e) (safe e _ (permit e)).2
  rw [←two,one]
  exact (safe f _ (permit f)).2

end BipartiteCopies
end BHPT.SmallCore
