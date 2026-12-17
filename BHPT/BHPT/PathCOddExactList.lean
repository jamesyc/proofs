module
public import BHPT.PathCOddQuota

@[expose] public section

/-! Advertised reservations become an exact edge ledger by containment
and cardinality. In particular an unadvertised edge cannot be silently
precharged, even if that edge is legal for the individual path. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

theorem perm_of_sub_of_card {α : Type} {P Q : List α}
    (nd : P.Nodup) (sub : P⊆Q) (cap : Q.length≤P.length) : P.Perm Q := by
  classical
  induction P generalizing Q with
  | nil => simpa using (List.length_eq_zero_iff.mp (by simpa using cap)).symm
  | cons a P ih =>
    have h := List.nodup_cons.mp nd
    have used : a∈Q := sub (List.mem_cons_self ..)
    have more : P⊆Q.erase a := by
      intro x hx
      have ne : x≠a := fun e => h.1 (e ▸ hx)
      exact (List.mem_erase_of_ne ne).2 (sub (List.mem_cons_of_mem _ hx))
    have ds : (Q.erase a).length≤P.length := by
      have e := List.length_erase_of_mem used
      simp only [List.length_cons] at cap
      omega
    exact (List.Perm.cons _ (ih h.2 more ds)).trans (List.perm_cons_erase used).symm

theorem FixedMenu.held_count_of_cover {v k : Nat} (M : FixedMenu v k)
    (cover : List (Fin k)) (inside : ∀ i∈M.fixedEdges,i∈cover) :
    M.heldEdges.length≤cover.length := by
  have nd : M.fixedEdges.Nodup := (List.nodup_finRange k).filter _
  simpa [FixedMenu.heldEdges] using List.Nodup.length_le_of_subset nd inside

def Named.offFixed {b m : Nat} {Fam : Family m}
    {BP : (i : Fin m) → BarePacking (Fam i)} {C : Plans BP} {A : Exterior C b}
    (N : Named A) (o : Fin (hostOrder b)) : List (Fin (hostOrder b)) :=
  (N.menu.fixed.map N.menu.names).filter (· != o)

end BHPT.PathCase.CPrecharge
