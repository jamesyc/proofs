module
public import BHPT.SmallCoreExceptionalLightCredit
public import BHPT.SmallCoreExceptionalLightSelection

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))

/-- The common light assay is stamped by the exact date of an
original guest, regardless of that guest's original vertex type. -/
structure LightMark (t w : Nat) where
  guest : Fin t
  label : Fin w
  weight : Nat
  before : Book w

def LightMark.fromDate (i : Fin t) {T : Tree} (ev : NamedEvent T w) : LightMark t w :=
  ⟨i,ev.label,ev.weight,ev.before⟩

def LightMark.single (x : Fin w) (r : LightMark t w) : Nat :=
  if r.label=x then r.weight else 0

def LightMark.pair (x y : Fin w) (r : LightMark t w) : Nat :=
  increment r.before x y r.label r.weight

/-- The physical light state extends the exact completed heavy debit;
the latter's recorded loads are not re-sampled or re-evaluated. -/
structure LightWorld where
  history : List (Edge (m+1+p))
  timeline : Z.EarlyRun Z.hostGraph Z.internalDebits history
  invoice : List (Fin (m+1+p)×Nat)
  meter : DonorMeters (m+1+p)
  oldLoad : Fin (m+1+p)→Nat
  paidMarks : List (LightMark t (m+1+p))

def LightWorld.start (A : Z.HeavyWorld t) (invoice : List (Fin (m+1+p)×Nat)) : Z.LightWorld (t:=t) :=
  ⟨A.paid,A.timeline,invoice,A.meter,A.loads,[]⟩

def LightWorld.load (S : Z.LightWorld (t:=t)) (y : Fin (m+1+p)) : Nat :=
  S.oldLoad y+mass S.paidMarks (LightMark.single y)

def LightWorld.alert (S : Z.LightWorld (t:=t)) (Q : List (Fin (m+1+p))) (cap : Nat) : Prop :=
  ∃ y∈Q,cap<S.load Z y

noncomputable def LightWorld.advance (S : Z.LightWorld (t:=t)) (i : Fin t)
    {Q W qBan wBan : List (Fin (m+1+p))}
    {C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W qBan wBan} (B : C.Payment) :
    Z.LightWorld (t:=t) :=
  ⟨B.after,B.march,B.newTips++S.invoice,B.nextMeter Z S.meter,S.oldLoad,
    S.paidMarks++B.original.events.map (LightMark.fromDate i)⟩

set_option genSizeOf false in
/-- Original dated witnesses certifying the exact concatenation of
the adaptive calls; each receipt starts at the previous paid edges. -/
inductive LightRun (Q W : List (Fin (m+1+p))) :
    List (Fin t)→Z.LightWorld (t:=t)→Z.LightWorld (t:=t)→Type where
  | done (S) : LightRun Q W [] S S
  | step {i I S E} {qBan wBan : List (Fin (m+1+p))}
      (C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W qBan wBan)
      (B : C.Payment)
      (rest : LightRun Q W I (S.advance Z jobs i B) E) :
        LightRun Q W (i::I) S E

def LightRun.noQuestionBan (Q W : List (Fin (m+1+p))) :
    {I : List (Fin t)}→{S E : Z.LightWorld (t:=t)}→Z.LightRun jobs Q W I S E→Prop
  | _,_,_,.done _ => True
  | _,_,_,.step (qBan:=qBan) _ _ tail => qBan=[] ∧ LightRun.noQuestionBan Q W tail

structure LightOutcome (Q W : List (Fin (m+1+p))) (cap : Nat)
    (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
    (I : List (Fin t)) (S : Z.LightWorld (t:=t)) where
  done : List (Fin t)
  pending : List (Fin t)
  all : done++pending=I
  last : Z.LightWorld (t:=t)
  exact : Z.LightRun jobs Q W done S last
  stops : pending≠[]→last.alert Z Q cap
  intact : valid pending last

abbrev lightScheduleCount : List (Fin t)→Nat
  | [] => 0
  | i::I => lightScheduleCount I+(sampled (jobs i).todo).length

/-- Preserve the chronological payment and defer the single draw to
the common signed market. A genuine stop is an idle branch; it does
not create or mark a new actual placement. -/
noncomputable def light_program (Q W : List (Fin (m+1+p))) (cap : Nat)
    (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
    (offer : ∀ i I (S : Z.LightWorld (t:=t)),valid (i::I) S→¬S.alert Z Q cap→
      ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan,
        ∀ B : C.Payment,valid I (S.advance Z jobs i B)) :
    (I : List (Fin t))→(S : Z.LightWorld (t:=t))→valid I S→
      Tape (Option (LightMark t (m+1+p))) (Z.LightOutcome jobs Q W cap valid I S) (m+1+p) (lightScheduleCount Z jobs I)
  | [],S,ready => .finish ⟨[],[],rfl,S,.done S,by simp,ready⟩
  | i::I,S,ready => by
    classical
    by_cases stop : S.alert Z Q cap
    · let sentinel : Fin (m+1+p) := ⟨0,by omega⟩
      exact Tape.inactive sentinel ⟨[],i::I,rfl,S,.done S,fun _=>stop,ready⟩
        (lightScheduleCount Z jobs I+(sampled (jobs i).todo).length)
    · let F := offer i I S ready stop
      let C := Classical.choose (Classical.choose_spec F)
      let still := Classical.choose_spec (Classical.choose_spec F)
      let tape := (HeavyDatedJob.LightChoice.taped (Z:=Z) (J:=jobs i) (C:=C) S.timeline).mapEvent
        (fun e=>some (LightMark.fromDate i e))
      let carry (B : C.Payment) := light_program Q W cap valid offer I (S.advance Z jobs i B) (still B)
      exact tape.bind fun B=>
        (carry B).mapFinal (fun E=>
          ⟨i::E.done,E.pending,congrArg (List.cons i) E.all,E.last,.step C B E.exact,E.stops,E.intact⟩)

theorem LightOutcome.all_if_safe {Q W : List (Fin (m+1+p))} {cap : Nat} {I : List (Fin t)}
    {valid : List (Fin t)→Z.LightWorld (t:=t)→Prop}
    {S : Z.LightWorld (t:=t)} (A : Z.LightOutcome jobs Q W cap valid I S)
    (safe : ∀ y∈Q,A.last.load Z y≤cap) : A.done=I := by
  have empty : A.pending=[] := by
    by_cases h : A.pending=[]
    · exact h
    · obtain ⟨y,ym,over⟩ := A.stops h
      exact False.elim (Nat.not_lt_of_ge (safe y ym) over)
  simpa only [empty,List.append_nil] using A.all

end BHPT.SmallCore.Regular.Layout
