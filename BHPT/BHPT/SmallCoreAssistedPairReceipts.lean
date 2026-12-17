module
public import BHPT.SmallCoreAssistedGuardPhysical

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {H B : Graph w} {old : List (Fin T.order)}
  (P : PartialEmbedding T.graph H old)

def directed (L : List (Payment T w)) : DirectedSystem w :=
  L.map (fun r => (P.image r.1.1,r.2))

theorem actual_head_list (L : List (Payment T w)) :
    (directed P L).map Prod.snd=L.map Prod.snd := by
  simp [directed,List.map_map,Function.comp_def]

theorem pair_receipt_good (E : DirectedSystem w) (no : noLoops E) (paid : List (Edge w))
    (known : orientedDebit E no⊆paid) (row : List (Payment T w))
    (bank : List (Fin T.order×Fin T.order)) (L : List (Payment T w))
    (a b : Fin w) (distinct : a≠b)
    (ticket : paysTest Prod.fst
      (fun t y => (debitForest B paid).Adj (P.image t.1) y ∧
        ∀ z∈[a,b],(debitForest B paid).Adj (P.image t.1) z)
      bank (.pair a b) row)
    (rowSub : row⊆L)
    (oldCenters : ∀ r∈row,r.1.1∈old) :
    Nonempty (PairReceipt E (directed P L) a b) := by
  have memA : a∈row.map Prod.snd := ticket.1.symm ▸ List.mem_cons_self
  have memB : b∈row.map Prod.snd := ticket.1.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨ra,ram,ha⟩ := List.mem_map.mp memA
  obtain ⟨rb,rbm,hb⟩ := List.mem_map.mp memB
  have rne : ra≠rb := fun eq => distinct (ha.symm.trans ((congrArg Prod.snd eq).trans hb))
  have pNe : ra.1.1≠rb.1.1 := by
    have cc := ticket.2.2
    exact cc ra ram rb rbm rne
  have different : P.image ra.1.1≠P.image rb.1.1 :=
    fun e => pNe (P.injectiveOn (oldCenters ra ram) (oldCenters rb rbm) e)
  have tailA : (debitForest B paid).Adj (P.image ra.1.1) b :=
    (ticket.2.1 ra ram).2.2 b (List.mem_cons_of_mem _ List.mem_cons_self)
  have tailB : (debitForest B paid).Adj (P.image rb.1.1) a :=
    (ticket.2.1 rb rbm).2.2 a List.mem_cons_self
  refine ⟨⟨P.image ra.1.1,P.image rb.1.1,different,
    List.mem_map.mpr ⟨ra,rowSub ram,Prod.ext rfl ha⟩,
    List.mem_map.mpr ⟨rb,rowSub rbm,Prod.ext rfl hb⟩,?_ ,?_⟩⟩
  · exact true_adapter_fresh no known ((debitForest B paid).adj_symm tailA)
  · exact true_adapter_fresh no known ((debitForest B paid).adj_symm tailB)

/-- A good-test row actually chooses each center from the common stock,
not just the adjacent-to-its-own-head condition retained in the paid
row. Reconstruct this stronger relation when reading the paid pair. -/
theorem pair_from_common_selection {α γ : Type} (center : α→γ) (ok : α→Fin w→Prop)
    (stock : List α) (a b : Fin w) (R : List (α×Fin w))
    (paid : paysTest center (fun t y => ok t y ∧ ∀ z∈[a,b],ok t z) stock (.pair a b) R) :
    (∀ r∈R,∀ z∈[a,b],ok r.1 z) := fun r rm => (paid.2.1 r rm).2.2

end BHPT.SmallCore.Assisted
