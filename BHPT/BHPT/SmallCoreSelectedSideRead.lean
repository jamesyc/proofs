module
public import BHPT.SmallCoreSelectedTipJoin
public import BHPT.SmallCoreSelectedLightTips

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster.CompletedRow
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family t} (A : Z.HeavyDateRoster trees)
  {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t}
  (row : CompletedRow Z A C U W i)

noncomputable def selectedBill {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t} (row : CompletedRow Z A C U W i) : List (Fin N×Nat) := (A.date i).selected.map (fun u=>(row.placed.image u,tipCount (trees i) u))

theorem new_core_names {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t} (row : CompletedRow Z A C U W i) :
    (newCore (trees i) (A.old i) (jobs Z A C i).fullLive).Perm
      ((jobs Z A C i).todo.map Prod.fst) := by
  let J := jobs Z A C i
  have all := row.cover.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  change (J.todo.reverse.map Prod.fst++J.old).Nodup at all
  have keep := List.nodup_append.mp all
  have nd := ((List.reverse_perm J.todo).map Prod.fst).nodup_iff.mp keep.1
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _ |>.filter _) nd).mpr
  intro u
  have first : u∈J.todo.reverse.map Prod.fst ↔ u∈J.todo.map Prod.fst := by
    simp only [List.map_reverse,List.mem_reverse]
  have close : u∈J.fullLive ↔ u∈J.todo.map Prod.fst ∨ u∈J.old := by
    change u∈J.todo.reverse.map Prod.fst++J.old ↔ _
    rw [List.mem_append,first]
  constructor
  · intro hu
    have z : u∈J.fullLive ∧ u∉A.old i := of_decide_eq_true (List.mem_filter.mp hu).2
    exact (close.mp z.1).resolve_right (fun h=>z.2 ((old_names_perm Z A C i).mem_iff.mp h))
  · intro hu
    have placed := close.mpr (.inl hu)
    refine List.mem_filter.mpr ⟨row.cover.mem_iff.mp placed,decide_eq_true ⟨placed,?_⟩⟩
    intro old
    exact keep.2.2 u (first.mpr hu) u ((old_names_perm Z A C i).mem_iff.mpr old) rfl

/-- The non-donor pool consumes exactly the selected tickets for this
row, even if it is enlarged by the disjoint passive labels. -/
theorem selected_delta {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t} (row : CompletedRow Z A C U W i) (S : List (Fin N)) (sub : U⊆S) (off : ∀ x∈W,x∉S) :
    (tipDelta row.placed S (A.old i)).Perm (row.selectedBill Z A) := by
  let J := jobs Z A C i
  let color : Fin (trees i).order→Bool := fun u=>decide (row.placed.image u∈S)
  have matchf : ((J.todo.map Prod.fst).filter color)=sampled J.todo := by
    unfold sampled
    rw [List.filter_map]
    apply congrArg (fun L : List (CoreMove (trees i).order)=>L.map Prod.fst)
    apply List.filter_congr
    intro u um
    cases tag : u.2
    · have donor : u.1∈donorSites J.todo :=
        List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨um,by simp [tag]⟩,rfl⟩
      simp [color,off _ (row.enteredDonors u.1 donor)]
    · have chosen : u.1∈sampled J.todo :=
        List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨um,tag⟩,rfl⟩
      have mem : u.1∈J.originalSelected := J.selectedExact ▸ chosen
      have there : row.placed.image u.1∈U := row.selected _ ((A.date i).sampled_todo.mem_iff.mp mem)
      simp [color,sub there]
  have book := ((row.new_core_names Z A).filter color).map
    (fun u=>(row.placed.image u,tipCount (trees i) u))
  rw [matchf,J.selectedExact] at book
  exact book.trans (((A.date i).sampled_todo).map _)

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster.CompletedRow
