module
public import BHPT.SmallCoreWeightedNormalize

@[expose] public section

/-! First-crossing stopped weighted chronology. After a stop its
formal remaining draws are forced zero observations; they do not
place trees, reserve edges, or contribute any variance. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs
open Chronology (Ledger Task ready options next)

namespace Run

def frozen (a : Fin w) : (n : Nat)→Run w n
  | 0 => .finish
  | n+1 => .draw [a] (by simp)
      (Law.normalize (by simp) (fun _ => 1) (by intro _; decide)) (fun _ => frozen a n)

end Run

namespace Score
variable {B : Rat} {R : Run w n}

def zeros (B0 : 0≤B) : ∀ {n : Nat} (R : Run w n),Score B R
  | _,.finish => .finish
  | _,.draw _ nd _ next =>
    .draw (nd:=nd) ⟨fun _ => 0,fun _ => ⟨Rat.le_refl,B0⟩⟩ (fun a => zeros B0 (next a))

theorem zeros_observed (B0 : 0≤B) (R : Run w n) (tr : List (Fin w)) :
    (zeros B0 R).observed tr=(0,0) := by
  induction R generalizing tr with
  | finish => rfl
  | draw A nd L next ih =>
    cases tr with
    | nil => rfl
    | cons a tr =>
      simp only [zeros,observed]
      split
      · rename_i h
        have tail := ih ⟨a,h⟩ tr
        rw [tail]
        have μ : (⟨(fun _ => 0),fun _ => ⟨Rat.le_refl,B0⟩⟩ : ScoreRow A B).mu L=0 :=
          L.average_const _
        rw [μ]
        simp [Rat.zero_add,Rat.sub_self]
      · rfl

def rawTotal : ∀ {n : Nat} {R : Run w n},Score B R→List (Fin w)→Rat
  | _,_,.finish,_ => 0
  | _,_,.draw _ _,[] => 0
  | _,_,.draw (A:=A) row rest,a::tr =>
    if yes : a∈A then row.value ⟨a,yes⟩+rawTotal (rest ⟨a,yes⟩) tr else 0

theorem observed_parts (T : Score B R) (tr : List (Fin w)) (live : R.Reached tr) :
    (T.observed tr).1+(T.observed tr).2=T.rawTotal tr := by
  induction T generalizing tr with
  | finish => cases live; simp [observed,rawTotal,Rat.zero_add]
  | draw row rest ih =>
    cases live with
    | @step _ _ _ _ _ a tr entered =>
      simp only [observed,rawTotal,dite_eq_left a.property]
      have e := ih a tr entered
      grind


theorem zeros_raw (B0 : 0≤B) (R : Run w n) (tr : List (Fin w)) (live : R.Reached tr) :
    (zeros B0 R).rawTotal tr=0 := by
  rw [←observed_parts (zeros B0 R) tr live,zeros_observed,Rat.zero_add]

end Score

variable {F : Family b} {r p : Nat}

noncomputable def actualLaw (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (S : Ledger F r) (t : Task F p r) (okay : ready P mode S t)
    (weight : Fin b→Rat) (positive : ∀ x,0<weight x) : Law (options P mode S t) :=
  Law.normalize (Nat.lt_of_lt_of_le (P.pos t.read.pool) okay.2)
    (fun x => weight x.val) (fun x => positive x.val)

inductive Program (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (a : Fin b) (stop : Ledger F r→Bool) (weight : Fin b→Rat) (positive : ∀ x,0<weight x) :
    (S : Ledger F r)→(T : List (Task F p r))→Run b T.length→Type where
  | finish (S : Ledger F r) : Program P mode a stop weight positive S [] .finish
  | frozen (S : Ledger F r) (T : List (Task F p r)) (stopped : stop S=true) :
    Program P mode a stop weight positive S T (.frozen a T.length)
  | moving (S : Ledger F r) (t : Task F p r) (T : List (Task F p r))
      (alive : stop S=false) (okay : ready P mode S t)
      (branches : {x // x∈options P mode S t}→Run b T.length)
      (entry : ∀ x,Program P mode a stop weight positive (next P mode S t okay x) T (branches x)) :
    Program P mode a stop weight positive S (t::T)
      (.draw (options P mode S t) (Chronology.options_nodup P mode S t) (actualLaw P mode S t okay weight positive) branches)

namespace Program
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b}
  {stop : Ledger F r→Bool} {weight : Fin b→Rat} {positive : ∀ x,0<weight x}

noncomputable def build (I : Ledger F r→List (Task F p r)→Prop)
    (available : ∀ S t T,I S (t::T)→stop S=false→ready P mode S t)
    (kept : ∀ S t T (_alive : stop S=false) (okay : ready P mode S t)
      (x : {x // x∈options P mode S t}),I S (t::T)→I (next P mode S t okay x) T) :
    (S : Ledger F r)→(T : List (Task F p r))→I S T→(R : Run b T.length)×
      Program P mode a stop weight positive S T R
  | S,[],_ => ⟨.finish,.finish S⟩
  | S,t::T,h => by
    by_cases already : stop S=true
    · exact ⟨.frozen a (t::T).length,.frozen S (t::T) already⟩
    · have alive : stop S=false := by
        cases h : stop S with
        | false => rfl
        | true => exact False.elim (already h)
      let okay := available S t T h alive
      let walk (x : {x // x∈options P mode S t}) :=
        build I available kept (next P mode S t okay x) T (kept S t T alive okay x h)
      let branches := fun x => (walk x).1
      exact ⟨.draw _ (Chronology.options_nodup P mode S t) (actualLaw P mode S t okay weight positive) branches,
        .moving S t T alive okay branches (fun x => (walk x).2)⟩

noncomputable def score {B : Rat} (B0 : 0≤B)
    (read : Ledger F r→Task F p r→Fin b→Rat)
    (valid : ∀ S t x,0≤read S t x ∧ read S t x≤B) :
    ∀ {S T R},Program P mode a stop weight positive S T R→Score B R
  | _,_,_,.finish _ => .finish
  | _,_,_,.frozen _ T _ => Score.zeros B0 (.frozen a T.length)
  | _,_,_,.moving S t T _ okay _ entry =>
      .draw (nd:=Chronology.options_nodup P mode S t)
        ⟨fun x => read S t x.val,fun x => valid S t x.val⟩ (fun x => score B0 read valid (entry x))

/-- An actual realized prefix either completes all tasks or stops at
its first over-cap state. It never tries to extend original trees
using the padded dummy labels. -/
inductive Used : Ledger F r→List (Task F p r)→List (Fin b)→Ledger F r→Prop
  | finished (S : Ledger F r) : Used S [] [] S
  | frozen (S : Ledger F r) (T : List (Task F p r)) (labels : List (Fin b))
      (stopped : stop S=true) : Used S T labels S
  | move (S : Ledger F r) (t : Task F p r) (T : List (Task F p r))
      (okay : ready P mode S t) (x : {x // x∈options P mode S t})
      (labels : List (Fin b)) (E : Ledger F r) :
      Used (next P mode S t okay x) T labels E→Used S (t::T) (x.val::labels) E

theorem reached_prefix {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length}
    (D : Program P mode a stop weight positive S T R) (tr : List (Fin b)) (live : R.Reached tr) :
    ∃ E,Used (P:=P) (mode:=mode) (stop:=stop) S T tr E := by
  induction D generalizing tr with
  | finish S => cases live; exact ⟨S,.finished S⟩
  | frozen S T h => exact ⟨S,.frozen S T tr h⟩
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      obtain ⟨E,legal⟩ := ih x tr went
      exact ⟨E,.move S t T okay x tr E legal⟩

theorem used_if_not_stopped {S E : Ledger F r} {T : List (Task F p r)} {tr : List (Fin b)}
    (D : Used (P:=P) (mode:=mode) (stop:=stop) S T tr E) (notStopped : stop E=false) :
    Chronology.Trace P mode S T tr E := by
  induction D with
  | finished S => exact .done S
  | frozen S T labels stopped => rw [notStopped] at stopped; contradiction
  | move S t T okay x labels E rem ih => exact .step S t T okay x labels E (ih notStopped)


/-- The endpoint and raw readout are certified by the same physical
prefix, with every counted term paid at the original task. -/
inductive Paid (read : Ledger F r→Task F p r→Fin b→Rat) :
    Ledger F r→List (Task F p r)→List (Fin b)→Ledger F r→Rat→Prop
  | finish (S : Ledger F r) : Paid read S [] [] S 0
  | freeze (S : Ledger F r) (T : List (Task F p r)) (labels : List (Fin b))
      (stopped : stop S=true) : Paid read S T labels S 0
  | move (S : Ledger F r) (t : Task F p r) (T : List (Task F p r))
      (okay : ready P mode S t) (x : {x // x∈options P mode S t})
      (labels : List (Fin b)) (E : Ledger F r) (m : Rat) :
      Paid read (next P mode S t okay x) T labels E m→
      Paid read S (t::T) (x.val::labels) E (read S t x.val+m)

theorem Paid.forget {read : Ledger F r→Task F p r→Fin b→Rat}
    {S E : Ledger F r} {T : List (Task F p r)} {tr : List (Fin b)} {m : Rat}
    (D : Paid (P:=P) (mode:=mode) (stop:=stop) read S T tr E m) :
    Used (P:=P) (mode:=mode) (stop:=stop) S T tr E := by
  induction D with
  | finish S => exact .finished S
  | freeze S T tr h => exact .frozen S T tr h
  | move S t T okay x tr E m rem ih => exact .move S t T okay x tr E ih


/-- Read the single physical endpoint of a reached weighted word.
An invalid word defaults to its current ledger; the proof interface
below always supplies the actual support witness. -/
noncomputable def realized : ∀ {S T R},Program P mode a stop weight positive S T R→
    List (Fin b)→Ledger F r
  | _,_,_,.finish S,_ => S
  | _,_,_,.frozen S _ _,_ => S
  | _,_,_,.moving S _ _ _ _ _ _,[] => S
  | _,_,_,.moving S t _ _ _ _ entry,x::tr =>
    if yes : x∈options P mode S t then realized (entry ⟨x,yes⟩) tr else S

theorem reached_paid {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length}
    (D : Program P mode a stop weight positive S T R) (tr : List (Fin b)) (live : R.Reached tr)
    (B0 : 0≤B) (read : Ledger F r→Task F p r→Fin b→Rat)
    (valid : ∀ S t x,0≤read S t x ∧ read S t x≤B) :
    Paid (P:=P) (mode:=mode) (stop:=stop) read S T tr (D.realized tr) ((D.score B0 read valid).rawTotal tr) := by
  induction D generalizing tr with
  | finish S =>
    cases live
    exact Paid.finish S
  | frozen S T stopped =>
    change Paid read S T tr S ((Score.zeros B0 (.frozen a T.length)).rawTotal tr)
    rw [Score.zeros_raw B0 _ tr live]
    exact Paid.freeze S T tr stopped
  | moving S t T alive okay branches entry ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [score,Score.rawTotal,realized,dite_eq_left x.property]
      exact Paid.move S t T okay x tr _ _ (ih x tr went)

theorem actual_named_mean (S : Ledger F r) (t : Task F p r) (okay : ready P mode S t)
    (j : Fin b) (v : Rat) :
    (actualLaw P mode S t okay weight positive).average
      (fun x => if x.val=j then v else 0)=
      if j∈options P mode S t then v*weight j/rowMass (options P mode S t) weight else 0 :=
  Law.named_hit_mean (Chronology.options_nodup P mode S t)
    (Nat.lt_of_lt_of_le (P.pos t.read.pool) okay.2) weight (fun x _ => positive x) v j

end Program
end BHPT.SmallCore.BlockEligibility.Weighted
