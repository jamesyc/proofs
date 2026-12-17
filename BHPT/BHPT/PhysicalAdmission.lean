module
public import BHPT.PhysicalPosted
public import BHPT.TerminalOrdinaryDynamic

@[expose] public section

/-! Local admission on the same native word as both main and backup
pressure. Positive terms cannot meet a selected edge or slot. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot Binary

variable {g K w l v n : Nat} {F : Family g} (S : Stage F K w l v)
    (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {Z : List (Fin v)} {r : Nat}
    {A : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub}
    (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    {p : Rat} {pair cap b : Nat}

variable {Q : NativeAnchorState (S.result crop) v (X.oldSlots ((M.namedStock same).allocation paid)) (X.oldEdges ((M.namedStock same).allocation paid))} {tr : Trace v}
    (run : NativeAnchorRun (S.sound crop) p (S.freshStart crop X ((M.namedStock same).allocation paid) pair cap) ((S.freshStart crop X ((M.namedStock same).allocation paid) pair cap)).cur.todo)
    (hit : run.Reaches Q tr)
    (P : NativeAnchorPaint v g 5)
    (rule : run.Consistent (fun Y=>Y.ShortReady X.hub r pair cap b) (fun Y i h row=>
      row.tags=(aux P).tags (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ ∧
      row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)))

include hit in
theorem reached_old : X.extendsOld ((M.namedStock same).allocation paid) Q.cur.label := by
  intro i a m
  exact (BulkPulse.retained run hit (List.mem_append_left _ m)).trans
    (S.fresh_preserves crop X ((M.namedStock same).allocation paid) pair cap i a m)

include hit rule in
theorem reached_painted : PaintedNew (aux P) (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ Q := by
  refine run.reached_painted_new (aux P) (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ ?_
    (fun Y=>Y.ShortReady X.hub r pair cap b)
    (fun Y i h row=>row.charge=anchorCharge (S.result crop) i
      ((S.result crop i).current (Y.cur.A i).1 h)) rule hit
  constructor
  · intro i y m
    exact False.elim (List.not_mem_nil m)
  · intro e m
    exact False.elim (List.not_mem_nil m)

include rule in
theorem posted_admission (gfar : Q.cur.GuestFar) (home : Q.cur.S.fixedHubs=X.hub)
    (rad : r≤Q.cur.S.radius) (stocks : (T.colors.bulkPaint t scale protect).stock=P.stock)
    (slot : P.slotColor=2) (edge : P.directColor=2)
    (a : Fin (S.result crop).jobs.length) (backup : Bool) :
    let old := (M.namedStock same).allocation paid
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    let G := Expansion.settledProgram T t scale protect r run hit (S.fresh_empty crop X old pair cap)
      gfar home rad backup
    (G.menu a).LocalAdmitted st M.σ := by
  intro old st G
  let empty := S.fresh_empty crop X old pair cap
  refine Expansion.settled_menu_local_admission T t scale protect r run hit empty gfar home rad
    st M.σ old.paidSites old.physicalEdges rfl rfl a backup ?_
  intro shape menu V pos
  have kept := (M.namedStock same).painted_word_avoids_paid_pins paid menu.provisional M.σ V pos
  have ink := Expansion.settled_menu_inks T t scale protect r run hit empty gfar home rad a backup
  have sd (i) : menu.slot i≠(aux P).slotColor := by
    change (Expansion.settledMenu T t scale protect r run hit empty gfar home rad a backup).slot i≠P.slotColor
    rw [ink.1,slot]
    cases backup <;> decide
  have ed (e) (_ : e∈shape.graph.edges) : menu.edge e≠(aux P).directColor := by
    change (Expansion.settledMenu T t scale protect r run hit empty gfar home rad a backup).edge e≠P.directColor
    rw [ink.2,edge]
    split
    · decide
    split <;> decide
  have painted := S.reached_painted crop X T t scale protect M same paid run hit P rule
  have fresh := painted.word_avoids_new menu.provisional stocks sd ed V pos
  exact ⟨fun i m=>(List.mem_append.mp m).elim (kept.1 i) (fresh.1 i),
    fun e h m=>(List.mem_append.mp m).elim (kept.2 e h) (fresh.2 e h)⟩

end BHPT.AtomPrep.Decomp.Stage
