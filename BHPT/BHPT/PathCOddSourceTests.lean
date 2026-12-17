module
public import BHPT.PathCOddHallReads

@[expose] public section

/-! A Stage-B singleton-neighbour test at the actual odd center is the
literal Hall degree or codegree on the genuine residual star. Neither
the order of the finite lists nor fractional relabeling enters. -/
namespace BHPT.PathCase.OddRow
open BHPT.SmallCore

variable {v : Nat} (H : Graph v) (o : Fin v)

theorem stock_read (p : Fin v→Bool) :
    (oddNeighbors H o).countP p =
      (PathMenu.eligible (k:=0) H (fun _ => p) 0 [o]).length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  have nd : (PathMenu.eligible (k:=0) H (fun _ => p) 0 [o]).Nodup := (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup ((oddNeighbors_nd H o).filter p)
    nd).mpr
  intro x
  rw [List.mem_filter,oddNeighbors_member,PathMenu.mem_eligible]
  constructor
  · rintro ⟨adj,good⟩
    exact ⟨good,fun y hy => (List.mem_singleton.mp hy).symm ▸ H.adj_symm adj⟩
  · rintro ⟨good,adj⟩
    exact ⟨H.adj_symm (adj o (List.mem_cons_self ..)),good⟩

end BHPT.PathCase.OddRow
