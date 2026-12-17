module
public import BHPT.PathCaseAGuardedTape
public import BHPT.AtomDecompGstage

@[expose] public section

/-! The leaf roster used before selecting the raw tape uses only
installed skeleton labels. Its exact change after ordinary finish is
the trimmed free-slot mask, not the list of parents being tested. -/
namespace BHPT.AtomPrep.Parity.Program
open BHPT.SmallCore BHPT.AtomPrep.Decomp BHPT.PathCase
variable {g n K w l N : Nat} {F : Family g} {W : Batch F}
  (S : Program W K w l N) (I : S.D.Installed (hostOrder n))

def predrawRoster (allowed : Fin g→Fin (hostOrder n)→Bool) : LeafRoster (hostOrder n) g where
  count := W.ids.length
  guest i := (W.ids.get i).1
  parent i := I.label (W.ids.get i).1 (W.parent (W.ids.get i))
  allowed := allowed

variable {T : (i : Fin g)→BarePacking (W.family i)} (C : Plans T)
  (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))
  (Q : PaidOrdinaryAtoms ((S.trim C high ok).templates I))

theorem exact_predraw_roster (V : W.Ports (S.exterior C high ok I Q)) :
    W.roster (S.exterior C high ok I Q) V=S.predrawRoster I V.ok := by
  have par : (fun i : Fin W.ids.length =>
    (S.exterior C high ok I Q).image (W.ids.get i).1 (W.parent (W.ids.get i))) =
      fun i => I.label (W.ids.get i).1 (W.parent (W.ids.get i)) := by
    funext i
    exact S.true_parent C high ok I Q _ _ (W.mem_ids.mp (List.get_mem W.ids i))
  unfold Batch.roster predrawRoster
  rw [par]

theorem parent_cap_from_scaffold (V : W.Ports (S.exterior C high ok I Q)) (z : Fin (hostOrder n)) :
    (S.predrawRoster I V.ok).parentCount z ≤
      2*(AtomDecomposition.Trim.anchorOwners I z).length := by
  rw [←S.exact_predraw_roster I C high ok Q V]
  refine S.parent_cap C high ok I Q V z _ ?_
  intro i x hx label
  have m : x∈(S.D i).anchors :=
    List.mem_append_left _ (List.mem_append_left _ hx)
  refine List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr ?_⟩
  exact List.mem_map.mpr ⟨x,m,label⟩

end BHPT.AtomPrep.Parity.Program
