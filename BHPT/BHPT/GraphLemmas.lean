module
public import BHPT.Model

@[expose] public section

/-! Kernel-checked elementary boundary facts for the packing model. -/

namespace BHPT

namespace Edge

private theorem ext_val {a b : Edge v}
    (lo : a.low.val = b.low.val) (hi : a.high.val = b.high.val) : a = b :=
  Subtype.ext (Prod.ext (Fin.ext lo) (Fin.ext hi))

theorem lift_injective {a b : Edge v} (h : a.lift = b.lift) : a = b := by
  apply ext_val
  · exact congrArg (fun c : Edge (v+1) => c.low.val) h
  · exact congrArg (fun c : Edge (v+1) => c.high.val) h

theorem last_injective {a b : Fin v} (h : last a = last b) : a = b :=
  Fin.ext (congrArg (fun c : Edge (v+1) => c.low.val) h)

theorem lift_ne_last (a : Edge v) (b : Fin v) : a.lift ≠ last b := by
  intro h
  have h' := congrArg (fun c : Edge (v+1) => c.high.val) h
  change a.high.val = v at h'
  exact (Nat.ne_of_lt a.high.isLt) h'

theorem mem_complete : ∀ {v} (e : Edge v), e ∈ complete v
  | 0, e => Fin.elim0 e.low
  | v+1, e => by
    have lt : e.low.val < e.high.val := e.property
    have top : e.high.val < v+1 := e.high.isLt
    let x : Fin v := ⟨e.low.val, by omega⟩
    change e ∈ (complete v).map lift ++ (List.finRange v).map last
    apply List.mem_append.mpr
    by_cases h : e.high.val < v
    · let y : Fin v := ⟨e.high.val,h⟩
      let f : Edge v := ⟨(x,y),lt⟩
      exact .inl (List.mem_map.mpr ⟨f, mem_complete f, ext_val rfl rfl⟩)
    · have hlast : v = e.high.val := by omega
      exact .inr (List.mem_map.mpr ⟨x, List.mem_finRange x, ext_val rfl hlast⟩)

theorem complete_nodup (v : Nat) : (complete v).Nodup := by
  induction v with
  | zero => exact List.nodup_nil
  | succ v ih =>
    simp only [complete, List.nodup_append]
    refine ⟨List.Pairwise.map lift (fun _ _ ne eq => ne (lift_injective eq)) ih,
      List.Pairwise.map last (fun _ _ ne eq => ne (last_injective eq)) (List.nodup_finRange v), ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact lift_ne_last x y

def graphComplete (v : Nat) : Graph v := ⟨complete v, complete_nodup v⟩

end Edge

namespace Graph

theorem adj_symm (G : Graph v) {x y : Fin v} (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e,he,hxy | hxy⟩ := h
  · exact ⟨e,he,.inr ⟨hxy.2,hxy.1⟩⟩
  · exact ⟨e,he,.inl ⟨hxy.2,hxy.1⟩⟩

theorem adj_irrefl (G : Graph v) (x : Fin v) : ¬G.Adj x x := by
  rintro ⟨e,_,h | h⟩
  · exact e.low_ne_high (h.1.symm.trans h.2)
  · exact e.low_ne_high (h.2.symm.trans h.1)

theorem adj_complete {x y : Fin v} : (Edge.graphComplete v).Adj x y ↔ x ≠ y := by
  refine ⟨?_,?_⟩
  · intro h e
    subst y
    exact (Edge.graphComplete v).adj_irrefl x h
  · intro ne
    let e := Edge.ofDistinct x y ne
    refine ⟨e, Edge.mem_complete e, ?_⟩
    dsimp [e]
    unfold Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

end Graph

@[simp] theorem length_paidEdges (F : Family m)
    (f : (i : Fin m) → Edge.Embedding (F i).order (hostOrder n)) :
    (paidEdges F f).length = totalEdges F := by
  simp only [paidEdges, totalEdges, Series, Tree.size, List.length_flatten, List.map_ofFn]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  exact List.length_map (Edge.map (f i))

namespace Packing

/-- Equality in the guest-edge budget forces literal coverage of each
host edge, not only absence of collisions. -/
theorem covers (P : Packing n F) (exactBudget : totalEdges F = hostBudget n)
    (e : Edge (hostOrder n)) : e ∈ paidEdges F P.embeddings := by
  apply Classical.byContradiction
  intro h
  have hn : (e :: paidEdges F P.embeddings).Nodup :=
    List.nodup_cons.mpr ⟨h, P.disjoint⟩
  have hl := hn.length_le_of_subset
    (l₂ := Edge.complete (hostOrder n)) (fun {x} _ => Edge.mem_complete x)
  simp only [List.length_cons, length_paidEdges, exactBudget, exactHostBudget] at hl
  omega

theorem decomposes (P : Packing n F) (h : totalEdges F = hostBudget n) :
    (paidEdges F P.embeddings).Perm (Edge.complete (hostOrder n)) :=
  (List.perm_ext_iff_of_nodup P.disjoint (Edge.complete_nodup _)).mpr
    (fun e => ⟨fun _ => Edge.mem_complete e, fun _ => P.covers h e⟩)

end Packing
end BHPT
