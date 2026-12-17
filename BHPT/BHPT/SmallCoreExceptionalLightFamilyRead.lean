module
public import BHPT.SmallCoreExceptionalLightFamily
public import BHPT.SmallCoreExceptionalLightTapeSplit

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected.Light
variable {m t g : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
variable (Q W : List (Fin (m+1+p))) (cap : Nat)
variable (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
variable (offer : ∀ i I (S : Z.LightWorld (t:=t)),valid (i::I) S→¬S.alert Z Q cap→
  ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan,
    ∀ B : C.Payment,valid I (S.advance Z jobs i B))

/-- After the only light choice, the scored non-idle events are
literally the new marks of the very same paid family end-state. -/
theorem light_program_certificate (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    (tr : List (Fin (m+1+p))) (es : List (Option (LightMark t (m+1+p))))
    (A : Z.LightOutcome jobs Q W cap valid I S)
    (seen : (Z.light_program jobs Q W cap valid offer I S ready).read tr=some (es,A)) :
    A.exact.noQuestionBan Z jobs Q W ∧ (A.last.oldLoad=S.oldLoad ∧ A.last.paidMarks=S.paidMarks++es.filterMap id) := by
  classical
  induction I generalizing S tr es with
  | nil =>
    cases tr with
    | nil =>
      simp only [light_program,Tape.read,Option.some.injEq,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl⟩
      exact ⟨True.intro,rfl,(List.append_nil _).symm⟩
    | cons a tail => contradiction
  | cons i I ih =>
    by_cases stop : S.alert Z Q cap
    · rw [light_program,dite_eq_left stop] at seen
      obtain ⟨allNone,finish⟩ := Tape.inactive_read _ _ _ _ _ _ seen
      rw [finish,allNone]
      have nilMark (a : Nat) : (List.replicate a (none : Option (LightMark t (m+1+p)))).filterMap id=[] := by
        induction a with
        | zero => rfl
        | succ a ih => simp [List.replicate_succ,ih]
      rw [nilMark,List.append_nil]
      exact ⟨True.intro,rfl,rfl⟩
    · rw [light_program,dite_eq_right stop] at seen
      let X := offer i I S ready stop
      let wBan := Classical.choose X
      let C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan :=
        Classical.choose (Classical.choose_spec X)
      let still := Classical.choose_spec (Classical.choose_spec X)
      let R₀ := HeavyDatedJob.LightChoice.taped (Z:=Z) (J:=jobs i) (C:=C) S.timeline
      let translate := fun (e : NamedEvent (fam i) (m+1+p)) => some (LightMark.fromDate i e)
      let tape := R₀.mapEvent translate
      let carry (B : C.Payment) := Z.light_program jobs Q W cap valid offer I (S.advance Z jobs i B) (still B)
      let extend (B : C.Payment) (E : Z.LightOutcome jobs Q W cap valid I (S.advance Z jobs i B)) :
          Z.LightOutcome jobs Q W cap valid (i::I) S :=
        ⟨i::E.done,E.pending,congrArg (List.cons i) E.all,E.last,.step C B E.exact,E.stops,E.intact⟩
      change (tape.bind (fun B=>(carry B).mapFinal (extend B))).read tr=some (es,A) at seen
      obtain ⟨u,v,e,b,more,same,readback,left,right⟩ :=
        Tape.read_bind_split (fun B=>(carry B).mapFinal (extend B)) tape tr es A seen
      change (R₀.mapEvent translate).read u=some (e,b) at left
      rw [Tape.map_event_read] at left
      change ((carry b).mapFinal (extend b)).read v=some (more,A) at right
      rw [Tape.map_read] at right
      cases eq₀ : R₀.read u with
      | none => simp [eq₀] at left
      | some lastDate =>
        obtain ⟨events,receipt⟩ := lastDate
        simp only [eq₀,Option.map_some,Option.some.injEq,Prod.mk.injEq] at left
        rcases left with ⟨rfl,rfl⟩
        have source := HeavyDatedJob.LightChoice.taped_reads (Z:=Z) (J:=jobs i) (C:=C) S.timeline
          u events receipt eq₀
        cases eq₁ : (carry receipt).read v with
        | none => simp [eq₁] at right
        | some later =>
          obtain ⟨rest,fin⟩ := later
          simp only [eq₁,Option.map_some,Option.some.injEq,Prod.mk.injEq] at right
          rcases right with ⟨rfl,rfl⟩
          have z := ih _ (still receipt) v rest fin eq₁
          have marked : (events.map translate).filterMap id=events.map (LightMark.fromDate i) := by
            induction events with
            | nil => rfl
            | cons e es ih => simp [translate]
          rw [readback,List.filterMap_append,marked]
          refine ⟨⟨rfl,z.1⟩,?_⟩
          change fin.last.oldLoad=S.oldLoad ∧ fin.last.paidMarks=_
          refine ⟨z.2.1,?_⟩
          rw [z.2.2]
          change (S.paidMarks++receipt.original.events.map (LightMark.fromDate i))++rest.filterMap id=_
          rw [source.2,List.append_assoc]

theorem light_program_reads (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    (tr : List (Fin (m+1+p))) (es : List (Option (LightMark t (m+1+p))))
    (A : Z.LightOutcome jobs Q W cap valid I S)
    (seen : (Z.light_program jobs Q W cap valid offer I S ready).read tr=some (es,A)) :
    A.last.oldLoad=S.oldLoad ∧ A.last.paidMarks=S.paidMarks++es.filterMap id :=
  (Z.light_program_certificate jobs Q W cap valid offer I S ready tr es A seen).2

theorem light_program_unbanned (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    (tr : List (Fin (m+1+p))) (es : List (Option (LightMark t (m+1+p))))
    (A : Z.LightOutcome jobs Q W cap valid I S)
    (seen : (Z.light_program jobs Q W cap valid offer I S ready).read tr=some (es,A)) :
    A.exact.noQuestionBan Z jobs Q W :=
  (Z.light_program_certificate jobs Q W cap valid offer I S ready tr es A seen).1

end BHPT.SmallCore.Regular.Layout
