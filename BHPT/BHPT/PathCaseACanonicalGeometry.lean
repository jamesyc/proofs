module
public import BHPT.PathCaseACanonicalBoard
public import BHPT.PathCaseARecropGeometry

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge AtomDecomposition.Expansion PathCase FamilyAnchorState NativeAnchorRun
variable {g K w l v r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (v0 : 0<v)
    {Q : Fin g→List (Fin v)} {E : List (Edge v)}
    {A Z : NativeAnchorState S.D v Q E} {W₀ : List (Fin g)}
    {p : Rat} {good : S.D.Sound} (run : NativeAnchorRun good p A W₀) {tr : Trace v}
    (reach : run.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : Z.cur.GuestFar) (rad : r≤Z.cur.S.radius)
    {H : List (HubPlacement v g)} (home : Z.cur.S.fixedHubs=H)

include reach empty gfar rad home in
/-- The actual reached original labels instantiate an admissible key
for every cropped job; no per-job anchor feasibility is still assumed. -/
theorem canonical_path_admissible_reached (a : Fin (S.trim C high ok).body.jobs.length) :
    S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r) v0
      (S.realized_path_key C high ok (R:=R) (Z.install good (reach.length_done run).2).label a) := by
  unfold PathKeyAdmissible
  change _ ∧ _
  rw [S.realized_path_key_template C high ok v0 _ a (fun _ _=>true) (fun _=>true)]
  rw [←home]
  exact (S.trim C high ok).recrop.settled_crop_base Z.cur good (reach.length_done run).2
    gfar (reach.link_far run (A.cur.link_far_at_start empty)) rad R a

end BHPT.AtomPrep.Parity.Program
