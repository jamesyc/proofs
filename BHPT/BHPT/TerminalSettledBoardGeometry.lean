module
public import BHPT.TerminalScaffoldPalette
public import BHPT.TerminalAnchorSeparation
public import BHPT.TerminalNativeBoardMenu

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion

open PinMerge PinColor Coins Nibble FamilyAnchorState
variable {v g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
variable {R : D.Expansion} {X : U.Scaffold v}
variable {J : TipBook R X n} {O : Fin g→List (Fin v)} {E : List (Edge v)}

/-- The exact native board key selected by a reachable paid trace
is admissible. The bridge certificate reuses that trace; no
auxiliary draw or generic all-label separation is needed. -/
theorem settled_board_admissible {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (h : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (r : Nat) (rad : r≤P.cur.S.radius) (a : Fin D.jobs.length) (aux : Bool) :
    BoardAdmissible (J:=J) r ⟨a,R.nativeBoardFixed P.cur.label a,R.prior P.cur.label a,aux⟩ := by
  have b := P.cur.settled_job_base good (h.length_done run).2 gfar
    (h.link_far run (A.cur.link_far_at_start empty)) rad R a (fun _ _ => true) (fun _ => true)
  unfold BoardAdmissible
  rw [board_shape_recovers P.cur.label a aux (fun _ _ => true) (fun _ => true),←home]
  exact b

/-- The concrete old-skeleton palette gives separated literal
port tags for every legal word of the same actual board entry. -/
theorem settled_board_tags_far {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (h : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (rad : r≤P.cur.S.radius) (a : Fin D.jobs.length) (aux : Bool) :
    let e : NativeBoardKey D v := ⟨a,R.nativeBoardFixed P.cur.label a,R.prior P.cur.label a,aux⟩
    ∃ ad : BoardAdmissible (J:=J) r e,
      ((boardLocal T t scale protect X.scaffoldPalette r e ad).book aux).far (rosterHome X.hub) r := by
  intro e
  let ad := settled_board_admissible (J:=J) run h empty gfar home r rad a aux
  let L := boardLocal T t scale protect X.scaffoldPalette r e ad
  exact ⟨ad,L.ground.far ad.2 (L.fence aux)⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion
