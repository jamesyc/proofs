module
public import BHPT.SmallCoreAssistedResidual

@[expose] public section

/-! Build the final debit receipt one paid system at a time, against
the actual graph after all previous systems were paid. -/
namespace BHPT.SmallCore
namespace AssistedPayments

def start (base : Graph w) (cover : List (Fin w)) (cap : Nat) :
    AssistedPayments base cover 0 cap where
  systems := []
  count := rfl
  eachSize := by simp
  eachHits := by simp
  disjoint := by simp
  physical := by simp

variable {base : Graph w} {cover : List (Fin w)} {d cap : Nat}
    (A : AssistedPayments base cover d cap)

/-- Add one actual system, without claiming any earlier edge a second
time. The new system has the same cover set and scalar edge cap. -/
def push (E : List (Edge w)) (nd : E.Nodup) (live : E⊆A.residual.edges)
    (size : E.length≤cap) (hits : ∀ x∈cover,∃ e∈E,endpoint e x) :
    AssistedPayments base cover (d+1) cap where
  systems := A.systems++[E]
  count := by simp only [List.length_append,List.length_singleton,A.count]
  eachSize := by
    intro F h
    rcases List.mem_append.mp h with old | new
    · exact A.eachSize F old
    · exact (List.mem_singleton.mp new).symm ▸ size
  eachHits := by
    intro F h x hx
    rcases List.mem_append.mp h with old | new
    · exact A.eachHits F old x hx
    · exact (List.mem_singleton.mp new).symm ▸ hits x hx
  disjoint := by
    rw [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    refine List.nodup_append.mpr ⟨A.disjoint,nd,?_⟩
    intro e ep f fp eq
    exact (mem_debitForest.mp (live fp)).2 (eq ▸ ep)
  physical := by
    intro e he
    rw [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at he
    exact (List.mem_append.mp he).elim (fun h => A.physical h) (fun h => (mem_debitForest.mp (live h)).1)

theorem push_paid (E : List (Edge w)) (nd : E.Nodup) (live : E⊆A.residual.edges)
    (size : E.length≤cap) (hits : ∀ x∈cover,∃ e∈E,endpoint e x) :
    (A.push E nd live size hits).paid=A.paid++E := by
  change (A.systems++[E]).flatten=A.systems.flatten++E
  simp

/-- Replaying a push agrees on every edge with debiting that system
after the preceding residual was exposed. -/
theorem push_residual (E : List (Edge w)) (nd : E.Nodup) (live : E⊆A.residual.edges)
    (size : E.length≤cap) (hits : ∀ x∈cover,∃ e∈E,endpoint e x) (e : Edge w) :
    e∈(A.push E nd live size hits).residual.edges ↔ e∈(debitForest A.residual E).edges := by
  change e∈(debitForest base (A.push E nd live size hits).paid).edges ↔ _
  rw [push_paid]
  simp [mem_debitForest,List.mem_append]
  grind

end AssistedPayments
end BHPT.SmallCore
