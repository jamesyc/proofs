module
public import BHPT.SmallCoreExceptionalLightFamilyRead
public import BHPT.SmallCoreExceptionalLightEntries
public import BHPT.SmallCoreExceptionalLightDateMeans

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light.Tape
variable {Ev Out : Type} {w k : Nat}

theorem receipts_entries (T : Tape Ev Out w k) (tr : List (Fin w)) :
    T.receipts.entries tr=T.entries tr := by
  induction T generalizing tr with
  | finish => rfl
  | draw A pos nd evt next ih =>
    cases tr with
    | nil => rfl
    | cons x tr =>
      by_cases h : x∈A
      · simp only [receipts,entries,dite_eq_left h]
        rw [entries_mapFinal,ih ⟨x,h⟩]
      · simp [receipts,entries,h]

theorem inactive_entries (sentinel : Fin w) (state : Out) (k : Nat) (tr : List (Fin w)) :
    ∀ e∈(inactive (Event:=Ev) sentinel state k).entries tr,∀ x,e.event x=none := by
  induction k generalizing tr with
  | zero => exact fun _ h=>False.elim (List.not_mem_nil h)
  | succ k ih =>
    cases tr with
    | nil => exact fun _ h=>False.elim (List.not_mem_nil h)
    | cons x tr =>
      by_cases h : x∈[sentinel]
      · intro e em a
        simp only [inactive,entries,dite_eq_left h] at em
        rcases List.mem_cons.mp em with rfl|earlier
        · rfl
        · exact ih tr e earlier a
      · intro e em
        simp [inactive,entries,h] at em

end BHPT.SmallCore.ExceptionalSelected.Light.Tape

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected.Light
variable {m t g : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
variable (Q W : List (Fin (m+1+p))) (cap : Nat)

noncomputable def LightRun.paidEntries :
    {I : List (Fin t)}→{S U : Z.LightWorld (t:=t)}→
    Z.LightRun jobs Q W I S U→List (Tape.Entry (Option (LightMark t (m+1+p))) (m+1+p))
  | _,_,_,.done _ => []
  | _,_,_,.step (i:=i) C B tail =>
    (C.rawTape.entries B.original.draws).map
      (fun e=>e.mapEvent (fun a=>some (LightMark.fromDate i a)))++LightRun.paidEntries tail

variable (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
variable (offer : ∀ i I (S : Z.LightWorld (t:=t)),valid (i::I) S→¬S.alert Z Q cap→
  ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan,
    ∀ B : C.Payment,valid I (S.advance Z jobs i B))

/-- Exact decomposition of every attained conditional mean into the
actual completed dated menus plus the zero rows after a genuine
stop. The displayed suffix does not contribute any price. -/
theorem light_program_entered (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    (tr : List (Fin (m+1+p))) (es : List (Option (LightMark t (m+1+p))))
    (A : Z.LightOutcome jobs Q W cap valid I S)
    (seen : (Z.light_program jobs Q W cap valid offer I S ready).read tr=some (es,A)) :
    ∃ zeros : List (Tape.Entry (Option (LightMark t (m+1+p))) (m+1+p)),
      (Z.light_program jobs Q W cap valid offer I S ready).entries tr=A.exact.paidEntries Z jobs Q W++zeros ∧
      ∀ e∈zeros,∀ a,e.event a=none := by
  classical
  induction I generalizing S tr es with
  | nil =>
    cases tr with
    | nil =>
      simp only [light_program,Tape.read,Option.some.injEq,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl⟩
      exact ⟨[],rfl,fun _ no=>False.elim (List.not_mem_nil no)⟩
    | cons a tail => contradiction
  | cons i I ih =>
    by_cases stop : S.alert Z Q cap
    · rw [light_program,dite_eq_left stop] at seen ⊢
      obtain ⟨_,r⟩ := Tape.inactive_read _ _ _ _ _ _ seen
      rw [r]
      exact ⟨_,rfl,Tape.inactive_entries _ _ _ _⟩
    · rw [light_program,dite_eq_right stop] at seen ⊢
      let X := offer i I S ready stop
      let wBan := Classical.choose X
      let C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan :=
        Classical.choose (Classical.choose_spec X)
      let still := Classical.choose_spec (Classical.choose_spec X)
      let R₀ := HeavyDatedJob.LightChoice.taped (Z:=Z) (J:=jobs i) (C:=C) S.timeline
      let translate := fun (e : NamedEvent (fam i) (m+1+p)) => some (LightMark.fromDate i e)
      let tape := R₀.mapEvent translate
      let carry (B : C.Payment) := Z.light_program jobs Q W cap valid offer I
        (S.advance Z jobs i B) (still B)
      let extend (B : C.Payment) (E : Z.LightOutcome jobs Q W cap valid I (S.advance Z jobs i B)) :
          Z.LightOutcome jobs Q W cap valid (i::I) S :=
        ⟨i::E.done,E.pending,congrArg (List.cons i) E.all,E.last,.step C B E.exact,E.stops,E.intact⟩
      change (tape.bind (fun B=>(carry B).mapFinal (extend B))).read tr=some (es,A) at seen
      change ∃ zero,(tape.bind (fun B=>(carry B).mapFinal (extend B))).entries tr=
        A.exact.paidEntries Z jobs Q W++zero ∧ _ 
      obtain ⟨u,v,e,b,more,same,_,left,right⟩ :=
        Tape.read_bind_split (fun B=>(carry B).mapFinal (extend B)) tape tr es A seen
      rw [same,Tape.entries_bind tape _ u v e b left]
      change ((carry b).mapFinal (extend b)).read v=some (more,A) at right
      rw [Tape.map_read] at right
      rw [Tape.entries_mapFinal]
      change (R₀.mapEvent translate).read u=some (e,b) at left
      rw [Tape.map_event_read] at left
      cases eq₀ : R₀.read u with
      | none => simp [eq₀] at left
      | some tagged =>
        obtain ⟨events,receipt⟩ := tagged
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
          obtain ⟨zero,entry,quiet⟩ := ih _ (still receipt) v rest fin eq₁
          refine ⟨zero,?_,quiet⟩
          change (R₀.mapEvent translate).entries u++(carry receipt).entries v=_
          rw [Tape.entries_mapEvent,entry]
          change ((C.rawTape.receipts.mapFinal _).entries u).map _++_=_
          rw [Tape.entries_mapFinal,Tape.receipts_entries,←source.1]
          exact (List.append_assoc _ _ _).symm

end BHPT.SmallCore.Regular.Layout
