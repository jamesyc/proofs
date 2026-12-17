module
public import BHPT.PathChestFrozenWorld

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

theorem source_dominates (q : J.FReceipt G L S M) :
    S.length ≤ sideStock L G false ∧ S.length ≤ sideStock L G true ∧
    S.length ≤ crossStock L G := by
  let F := q.terminal
  have sub : F.residual.edges ⊆ G.edges := by
    unfold F
    rw [q.actual]
    exact q.complete.current_sub
  have e : F.pending = S := q.pending
  obtain ⟨l,h,x⟩ := F.block_lengths
  rw [e] at l h x
  refine ⟨?_,?_,?_⟩
  · rw [←l]
    change F.minus.edges.length ≤ (SideLayout.induced G L.left).edges.length
    apply F.minus.nodup.length_le_of_subset
    intro a ha
    rw [SideLayout.induced_mem]
    apply sub
    rw [←F.blocks.mem_iff]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  · rw [←h]
    change F.plus.edges.length ≤ (SideLayout.induced G L.right).edges.length
    apply F.plus.nodup.length_le_of_subset
    intro a ha
    rw [SideLayout.induced_mem]
    apply sub
    rw [←F.blocks.mem_iff]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  · rw [←x]
    change F.cross.length ≤ (L.crossing G).length
    apply F.cross_unique.length_le_of_subset
    intro a ha
    rw [SideLayout.crossing_mem]
    apply sub
    rw [←F.blocks.mem_iff]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))

theorem allocation (q : J.FReceipt G L S M) (hb : 1 ≤ b) (d : rowSize S r)
    (active : ∀ e ∈ G.edges, e.low ≠ L.special ∧ e.high ≠ L.special)
    (stock : G.edges.length = 3*S.length + 11*n) :
    Surplus b j r g (sideStock L G) (crossStock L G) := by
  have paid := guest_program_bound J hb
  have work := row_mass d
  have full := (L.actual_partition G active).length_eq
  simp only [List.length_append,List.length_map] at full
  change sideStock L G false + sideStock L G true + crossStock L G = G.edges.length at full
  have pred := source_dominates q
  have u : 11*n ≤ 33*g*b := Nat.le_trans (Nat.mul_le_mul_left _ paid)
    (Nat.le_of_eq (by grind))
  constructor
  · intro s;cases s <;> omega
  · intro s;cases s <;> omega
  · omega
  · omega

end BHPT.PathCase.StageG
