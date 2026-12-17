module
public import BHPT.PathChestChainSlot

@[expose] public section

/-! The original uniform menu, evaluated by summing genuine physical
and slot occupations. Each edge uses both orientations. No replacement
menu or second sample is used. -/
namespace BHPT.PathCase.StageG.Chain
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore BulkPattern

variable {v k : Nat} {H : Graph v}

private theorem run_term (R : Run H (k+4)) (e : Edge v) (i : Fin (k+4)) :
    indicator (R.edge i == e) =
      indicator (edgeHit i e.low e.high R.site) + indicator (edgeHit i e.high e.low R.site) := by
  have n := e.low_ne_high
  have back {x y : Fin v} (u : R.site i.castSucc=x) (t : R.site i.succ=y)
      (h : x≠y) : R.edge i=Edge.ofDistinct x y h := by subst x; subst y; rfl
  simp only [indicator,edgeHit,beq_iff_eq,decide_eq_true_eq]
  by_cases eq : R.edge i=e
  · have a := R.edge_ends i
    rw [eq] at a
    rcases a with a|a <;> rw [ite_eq_left eq] <;> simp [←a.1,←a.2,n,n.symm] <;> grind only
  · have u : ¬(R.site i.castSucc=e.low ∧ R.site i.succ=e.high) :=
      fun m => eq ((back m.1 m.2 n).trans e.canonical_low_high)
    have r : ¬(R.site i.castSucc=e.high ∧ R.site i.succ=e.low) :=
      fun m => eq ((back m.1 m.2 n.symm).trans e.canonical_high_low)
    simp only [ite_eq_right eq,ite_eq_right u,ite_eq_right r,Rat.zero_add]

private theorem run_sum (R : Run H (k+4)) (e : Edge v) :
    indicator (decide (e∈R.edges)) =
      ((List.finRange (k+4)).map fun i =>
         indicator (edgeHit i e.low e.high R.site) + indicator (edgeHit i e.high e.low R.site)).sum := by
  rw [List.map_congr_left (fun i _ => (run_term R e i).symm)]
  have eq := R.edges_distinct.count (a:=e)
  rw [List.count_eq_countP,Run.edges,List.countP_map,List.countP_eq_length_filter] at eq
  change (List.filter (fun i => R.edge i == e) (List.finRange (k+4))).length =
    if e∈R.edges then 1 else 0 at eq
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,eq]
  by_cases m : e∈R.edges <;> simp [m]

private theorem count_actual {g : Nat} (J : Piece H g (k+3)) (i : Fin (k+4)) (x y : Fin v) :
    ((J.actualCandidates (by omega)).countP fun R => edgeHit i x y (J.run R).site) =
      (J.schedule (by omega)).table.countP (fun E => edgeHit i x y E.toFun) := by
  let p := fun P : Edge.Embedding (k+5) v => edgeHit i x y P.toFun
  rw [Piece.actualCandidates,List.countP_map]
  have q := List.countP_attach (l:=(J.schedule (by omega)).table) (p:=p)
  rw [←q]
  apply List.countP_congr
  intro k _
  simp only [Function.comp_def,p,edgeHit,Piece.tableAtom_label]

variable {g t : Nat} (J : Fin t→Piece H g (k+3))

def roster : PieceRoster H g t := ⟨fun _ => k+3,J⟩

theorem free (a : Fin t) : 0 < (roster J).free a := by change 0<k+3; omega

theorem averaged_direct (a : Fin t) (i : Fin (k+4)) (x y : Fin v) :
    (roster J).average (free J) a (fun R =>
      indicator (edgeHit i x y (((roster J).job a).run R).site)) =
      directedMass ((roster J).job a) i x y := by
  let Q : Piece H g (k+3) := J a
  rw [PieceRoster.average_indicator]
  change ((((Q.actualCandidates (by omega)).countP fun R => edgeHit i x y (Q.run R).site):Nat):Rat)/
    (↑(Q.actualCandidates (by omega)).length) = directedMass Q i x y
  rw [Piece.actualCandidates_length,count_actual]
  rfl

noncomputable def realLoad (e : Edge v) :=
  baseLoad ((roster J).table (free J)) ((roster J).uniformWeight (free J)) (physicalToken t e)

/-- Exact two-orientation decomposition at a fixed physical edge. -/
theorem real_debit (e : Edge v) :
    realLoad J e =
      ((List.finRange t).map fun a => ((List.finRange (k+4)).map fun i =>
        directedMass ((roster J).job a) i e.low e.high +
        directedMass ((roster J).job a) i e.high e.low).sum).sum := by
  rw [realLoad,PieceRoster.load_total,PieceRoster.total_jobs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have h (R : AtomRealization ((roster J).templates a)) :
      indicator (uses (physicalToken t e) (⟨a,R⟩ : AtomChoice (roster J).templates)) =
        ((List.finRange (k+4)).map fun i =>
          indicator (edgeHit i e.low e.high (((roster J).job a).run R).site) +
          indicator (edgeHit i e.high e.low (((roster J).job a).run R).site)).sum := by
    let r : Run H (k+4) := ((roster J).job a).run R
    have er : r.edges=R.edges := Piece.run_edges _ _
    refine Eq.trans ?_ (run_sum r e)
    rw [er]
    simp [uses,indicator,R.exact_physical]
  rw [show (fun R : AtomRealization ((roster J).templates a) =>
      indicator (uses (physicalToken t e) (⟨a,R⟩ : AtomChoice (roster J).templates)))=_ from funext h,
    PieceRoster.average_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [PieceRoster.average_add,averaged_direct,averaged_direct]

noncomputable def roleBill (w d l h : Rat) (e : Edge v) :=
  ((List.finRange t).map fun a => ((List.finRange (k+4)).map fun i =>
    directedQuote ((roster J).job a) w d l h i e.low e.high +
    directedQuote ((roster J).job a) w d l h i e.high e.low).sum).sum

theorem real_load_band {w d l h : Rat}
    (sealed : ∀ a,sealedEnds (J a))
    (bands : ∀ a,PoolWindow ((roster J).job a) w d l h)
    (e : Edge v) (he : e∈H.edges) :
    roleBill J w d l h e ≤ realLoad J e ∧ realLoad J e ≤ roleBill J w d h l e := by
  have adj : H.Adj e.low e.high := ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  have add (a b c d : Rat) (h : a≤b) (k : c≤d) : a+c ≤ b+d := by grind only
  rw [real_debit,roleBill,roleBill]
  constructor
  · apply rat_sum_map_le
    intro a _
    apply rat_sum_map_le
    intro i _
    exact add _ _ _ _ (directed_band _ (bands a) (sealed a) i adj).1
      (directed_band _ (bands a) (sealed a) i (H.adj_symm adj)).1
  · apply rat_sum_map_le
    intro a _
    apply rat_sum_map_le
    intro i _
    exact add _ _ _ _ (directed_band _ (bands a) (sealed a) i adj).2
      (directed_band _ (bands a) (sealed a) i (H.adj_symm adj)).2

theorem slot_role (a : Fin t) (i : Fin (k+3)) (x : Fin v) :
    (roster J).role (free J) a i x = lockMass (J a) (slotLock i x) := by
  simp only [PieceRoster.role,PieceRoster.average_indicator]
  change ((((J a).actualCandidates (by omega)).countP fun r =>
    fits (single (k+3) i.val x) r.tuple):Rat)/((J a).actualCandidates (by omega)).length = _
  rw [Piece.actualCandidates_length,slot_count]
  rfl

noncomputable def slotBill (w d l h : Rat) (p : Fin g) (x : Fin v) :=
  ((List.finRange t).map fun a => ((List.finRange (k+3)).map fun i =>
    if (J a).guest=p then slotQuote (J a) i x w d l h else 0).sum).sum

theorem slot_load_band {w d l h : Rat}
    (sealed : ∀ a,sealedEnds (J a)) (bands : ∀ a,PoolWindow (J a) w d l h)
    (p : Fin g) (x : Fin v) :
    slotBill J w d l h p x ≤ (roster J).slotPrice (free J) p x ∧
    (roster J).slotPrice (free J) p x ≤ slotBill J w d h l p x := by
  unfold slotBill PieceRoster.slotPrice
  constructor
  · apply rat_sum_map_le
    intro a _
    apply rat_sum_map_le
    intro i _
    by_cases hp : (J a).guest=p
    · simp only [show ((roster J).job a).guest=(J a).guest from rfl,hp,ite_true]
      rw [slot_role J a i x]
      exact (slot_band _ i x (bands a) (sealed a)).1
    simp only [show ((roster J).job a).guest=(J a).guest from rfl,hp,ite_false,
      Rat.le_refl]
  · apply rat_sum_map_le
    intro a _
    apply rat_sum_map_le
    intro i _
    by_cases hp : (J a).guest=p
    · simp only [show ((roster J).job a).guest=(J a).guest from rfl,hp,ite_true]
      rw [slot_role J a i x]
      exact (slot_band _ i x (bands a) (sealed a)).2
    simp only [show ((roster J).job a).guest=(J a).guest from rfl,hp,ite_false,
      Rat.le_refl]

end BHPT.PathCase.StageG.Chain
