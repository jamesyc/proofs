module
public import BHPT.PathChestPressureRoles
public import BHPT.PathCaseMenuRoles
public import BHPT.PathChestActualPressure

@[expose] public section

/-! Stage E pointwise **physical** load. We count the two orientations of
each of the seven roles on the real uniform atom table; the two exterior
roles have one free factor, and the adjacent interior roles have one
additional forced anchor edge each. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit

variable {v : Nat} {H : Graph v}

private theorem run_term (R : Run H 7) (e : Edge v) (i : Fin 7) :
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

private theorem run_sum (R : Run H 7) (e : Edge v) :
    indicator (decide (e∈R.edges)) =
      ((List.finRange 7).map fun i =>
         indicator (edgeHit i e.low e.high R.site) + indicator (edgeHit i e.high e.low R.site)).sum := by
  rw [List.map_congr_left (fun i _ => (run_term R e i).symm)]
  have eq := R.edges_distinct.count (a:=e)
  rw [List.count_eq_countP,Run.edges,List.countP_map,List.countP_eq_length_filter] at eq
  change (List.filter (fun i => R.edge i == e) (List.finRange 7)).length =
    if e∈R.edges then 1 else 0 at eq
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,eq]
  by_cases m : e∈R.edges <;> simp [m]

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

theorem six_free (a : Fin t) : 0<E.roster.free a := by change 0<6; decide

theorem old_sealed (a : Fin t) : sealedEnds (E.roster.job a) := by
  have ends := (C (E.origin a).1).keeps_endpoints (E.origin a).2
  exact ⟨E.oldForbidden _ _ ends.1,E.oldForbidden _ _ ends.2⟩

private theorem count_actual {g : Nat} (J : Piece H g 6) (i : Fin 7) (x y : Fin v) :
    ((J.actualCandidates (by decide)).countP fun R => edgeHit i x y (J.run R).site) =
      (J.schedule (by decide)).table.countP (fun E => edgeHit i x y E.toFun) := by
  let p := fun P : Edge.Embedding 8 v => edgeHit i x y P.toFun
  rw [Piece.actualCandidates,List.countP_map]
  have q := List.countP_attach (l:=(J.schedule (by decide)).table) (p:=p)
  rw [←q]
  apply List.countP_congr
  intro k _
  simp only [Function.comp_def,p,edgeHit,Piece.tableAtom_label]

theorem averaged_direct (a : Fin t) (i : Fin 7) (x y : Fin (hostOrder b)) :
    E.roster.average (six_free E) a (fun R =>
      indicator (edgeHit i x y ((E.roster.job a).run R).site)) =
      directedMass (E.roster.job a) i x y := by
  let J : Piece G m 6 := E.roster.job a
  rw [PieceRoster.average_indicator]
  change ((((J.actualCandidates (by decide)).countP fun R => edgeHit i x y (J.run R).site):Nat):Rat)/
    (↑(J.actualCandidates (by decide)).length) = directedMass J i x y
  rw [Piece.actualCandidates_length,count_actual]
  rfl

noncomputable def realLoad (e : Edge (hostOrder b)) :=
  baseLoad (E.roster.table (six_free E)) (E.roster.uniformWeight (six_free E)) (physicalToken t e)

/-- Exact two-orientation decomposition at a fixed physical edge. -/
theorem real_debit (e : Edge (hostOrder b)) :
    realLoad E e =
      ((List.finRange t).map fun a => ((List.finRange 7).map fun i =>
        directedMass (E.roster.job a) i e.low e.high +
        directedMass (E.roster.job a) i e.high e.low).sum).sum := by
  rw [realLoad,PieceRoster.load_total,PieceRoster.total_jobs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have h (R : AtomRealization (E.roster.templates a)) :
      indicator (uses (physicalToken t e) (⟨a,R⟩ : AtomChoice E.roster.templates)) =
        ((List.finRange 7).map fun i =>
          indicator (edgeHit i e.low e.high ((E.roster.job a).run R).site) +
          indicator (edgeHit i e.high e.low ((E.roster.job a).run R).site)).sum := by
    let r : Run G 7 := (E.roster.job a).run R
    have er : r.edges=R.edges := Piece.run_edges _ _
    refine Eq.trans ?_ (run_sum r e)
    rw [er]
    simp [uses,indicator,R.exact_physical]
  rw [show (fun R : AtomRealization (E.roster.templates a) =>
      indicator (uses (physicalToken t e) (⟨a,R⟩ : AtomChoice E.roster.templates)))=_ from funext h,
    PieceRoster.average_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [PieceRoster.average_add,averaged_direct,averaged_direct]

noncomputable def roleBill (w d l h : Rat) (e : Edge (hostOrder b)) :=
  ((List.finRange t).map fun a => ((List.finRange 7).map fun i =>
    directedQuote (E.roster.job a) w d l h i e.low e.high +
    directedQuote (E.roster.job a) w d l h i e.high e.low).sum).sum

theorem real_load_band {w d l h : Rat}
    (bands : ∀ a,PoolWindow (E.roster.job a) w d l h)
    (e : Edge (hostOrder b)) (he : e∈G.edges) :
    roleBill E w d l h e ≤ realLoad E e ∧ realLoad E e ≤ roleBill E w d h l e := by
  have adj : G.Adj e.low e.high := ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  have add (a b c d : Rat) (h : a≤b) (k : c≤d) : a+c ≤ b+d := by grind only
  rw [real_debit,roleBill,roleBill]
  constructor
  · apply rat_sum_map_le
    intro a _
    apply rat_sum_map_le
    intro i _
    exact add _ _ _ _ (directed_band _ (bands a) (old_sealed E a) i adj).1
      (directed_band _ (bands a) (old_sealed E a) i (G.adj_symm adj)).1
  · apply rat_sum_map_le
    intro a _
    apply rat_sum_map_le
    intro i _
    exact add _ _ _ _ (directed_band _ (bands a) (old_sealed E a) i adj).2
      (directed_band _ (bands a) (old_sealed E a) i (G.adj_symm adj)).2

end BHPT.PathCase.StageG
