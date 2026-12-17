module
public import BHPT.SmallCoreWeightedNoStop

@[expose] public section

/-! A parent-first native walk may interleave three placement laws.
Good ordinary sites can use the full proportional law; good other
sites use the actual least-load label, and bad sites may use any
eligible singleton under their extra guard. No order is changed. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid
open SafePairs
open Chronology (Ledger Task ready options next)
variable {F : Family b} {r p : Nat}

structure Row (P : SampleFactorial.PoolLayout b p) (mode : Mode b) (S : Ledger F r) (t : Task F p r) where
  labels : List (Fin b)
  nodup : labels.Nodup
  law : Law labels
  legal : ∀ x∈labels,x∈options P mode S t

namespace Row

variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
  {S : Ledger F r} {t : Task F p r}

def lift (row : Row P mode S t) (x : {x // x∈row.labels}) :
    {x // x∈options P mode S t} :=
  ⟨x.val,row.legal x.val x.property⟩

noncomputable def weighted (okay : ready P mode S t)
    (weight : Fin b→Rat) (positive : ∀ x,0<weight x) : Row P mode S t :=
  ⟨options P mode S t,Chronology.options_nodup P mode S t,actualLaw P mode S t okay weight positive,fun _ h => h⟩

noncomputable def fixed (x : {x // x∈options P mode S t}) : Row P mode S t :=
  ⟨[x.val],by simp,Law.normalize (by simp) (fun _ => 1) (by intro; decide),fun y h =>
    (List.mem_singleton.mp h).symm ▸ x.property⟩

theorem finite_minimum (A : List α) (room : 0<A.length) (f : α→Rat) :
    ∃ x∈A,∀ y∈A,f x≤f y := by
  induction A with
  | nil => simp at room
  | cons a A ih =>
    by_cases h : 0<A.length
    · obtain ⟨x,xm,minimal⟩ := ih h
      by_cases p : f a≤f x
      · refine ⟨a,List.mem_cons_self,fun y ym => ?_⟩
        rcases List.mem_cons.mp ym with same | rest
        · subst y; exact Rat.le_refl
        · exact Rat.le_trans p (minimal y rest)
      · refine ⟨x,List.mem_cons_of_mem _ xm,fun y ym => ?_⟩
        rcases List.mem_cons.mp ym with same | rest
        · subst y; grind
        · exact minimal y rest
    · have hnil : A=[] := List.length_eq_zero_iff.mp (by omega)
      subst A
      refine ⟨a,List.mem_cons_self,fun y ym => ?_⟩
      have := List.mem_singleton.mp ym
      subst y
      exact Rat.le_refl

noncomputable def minimum (okay : ready P mode S t) (f : Fin b→Rat) :
    {x : Fin b // x∈options P mode S t ∧ ∀ y∈options P mode S t,f x≤f y} := by
  have e := finite_minimum (options P mode S t) (Nat.lt_of_lt_of_le (P.pos t.read.pool) okay.2) f
  exact ⟨Classical.choose e,Classical.choose_spec e⟩

noncomputable def least (okay : ready P mode S t) (f : Fin b→Rat) : Row P mode S t :=
  let x := minimum okay f
  fixed ⟨x.val,x.property.1⟩

theorem least_balanced (okay : ready P mode S t) (f : Fin b→Rat)
    (x : Fin b) (yes : x∈(least okay f).labels) :
    ∀ y∈options P mode S t,f x≤f y := by
  change x∈[(minimum okay f).val] at yes
  have e := List.mem_singleton.mp yes
  rw [e]
  exact (minimum okay f).property.2

theorem weighted_named (okay : ready P mode S t) (weight : Fin b→Rat) (positive : ∀ x,0<weight x)
    (z : Fin b) (v : Rat) :
    (weighted okay weight positive).law.average (fun x => if x.val=z then v else 0)=
      if z∈options P mode S t then v*weight z/rowMass (options P mode S t) weight else 0 :=
  Law.named_hit_mean (Chronology.options_nodup P mode S t)
    (Nat.lt_of_lt_of_le (P.pos t.read.pool) okay.2) weight (fun x _ => positive x) v z

end Row


inductive ChoiceKind | proportional | least | exceptional
  deriving DecidableEq

abbrev Policy (P : SampleFactorial.PoolLayout b p) (mode : Mode b) (F : Family b) (r : Nat) :=
  (S : Ledger F r)→(t : Task F p r)→ready P mode S t→Row P mode S t

noncomputable def choosePolicy (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (kind : Task F p r→ChoiceKind) (weight : Fin b→Rat) (positive : ∀ x,0<weight x)
    (price : Ledger F r→Task F p r→Fin b→Rat) : Policy P mode F r :=
  fun S t okay => match kind t with
  | .proportional => Row.weighted okay weight positive
  | .least => Row.least okay (price S t)
  | .exceptional => Row.least okay (fun _ => 0)

inductive Walk (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (a : Fin b) (stop : Ledger F r→Bool) (policy : Policy P mode F r) :
    (S : Ledger F r)→(T : List (Task F p r))→Run b T.length→Type where
  | finish (S : Ledger F r) : Walk P mode a stop policy S [] .finish
  | frozen (S : Ledger F r) (T : List (Task F p r)) (stopped : stop S=true) :
    Walk P mode a stop policy S T (.frozen a T.length)
  | move (S : Ledger F r) (t : Task F p r) (T : List (Task F p r))
      (alive : stop S=false) (okay : ready P mode S t) (row : Row P mode S t)
      (sound : row=policy S t okay)
      (future : {x // x∈row.labels}→Run b T.length)
      (rest : ∀ x,Walk P mode a stop policy (next P mode S t okay (row.lift x)) T (future x)) :
    Walk P mode a stop policy S (t::T) (.draw row.labels row.nodup row.law future)

namespace Walk
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b} {stop : Ledger F r→Bool}
  {policy : Policy P mode F r} {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length}

noncomputable def build (I : Ledger F r→List (Task F p r)→Prop)
    (available : ∀ S t T,I S (t::T)→stop S=false→ready P mode S t)
    (kept : ∀ S t T (okay : ready P mode S t) (_h : I S (t::T))
      (x : {x // x∈(policy S t okay).labels}),I (next P mode S t okay ((policy S t okay).lift x)) T) :
    (S : Ledger F r)→(T : List (Task F p r))→I S T→(R : Run b T.length)×Walk P mode a stop policy S T R
  | S,[],_ => ⟨.finish,.finish S⟩
  | S,t::T,h => by
    by_cases already : stop S=true
    · exact ⟨.frozen a (t::T).length,.frozen S (t::T) already⟩
    · have alive : stop S=false := by
        cases e : stop S with
        | false => rfl
        | true => exact False.elim (already e)
      let okay := available S t T h alive
      let row := policy S t okay
      let branch (x : {x // x∈row.labels}) :=
        build I available kept (next P mode S t okay (row.lift x)) T (kept S t T okay h x)
      exact ⟨.draw row.labels row.nodup row.law (fun x => (branch x).1),
        .move S t T alive okay row rfl _ (fun x => (branch x).2)⟩

noncomputable def score {B : Rat} (B0 : 0≤B)
    (read : Ledger F r→Task F p r→Fin b→Rat)
    (valid : ∀ S t x,0≤read S t x ∧ read S t x≤B) :
    ∀ {S T R},Walk P mode a stop policy S T R→Score B R
  | _,_,_,.finish _ => .finish
  | _,_,_,.frozen _ T _ => Score.zeros B0 (.frozen a T.length)
  | _,_,_,.move S t _ _ _ row _ _ rest =>
    .draw (nd:=row.nodup) ⟨fun x => read S t x.val,fun x => valid S t x.val⟩
      (fun x => score B0 read valid (rest x))

noncomputable def realized : ∀ {S T R},Walk P mode a stop policy S T R→List (Fin b)→Ledger F r
  | _,_,_,.finish S,_ => S
  | _,_,_,.frozen S _ _,_ => S
  | _,_,_,.move S _ _ _ _ _ _ _ _,[] => S
  | _,_,_,.move S _ _ _ _ row _ _ rest,x::tr =>
    if yes : x∈row.labels then realized (rest ⟨x,yes⟩) tr else S

theorem reached_paid (D : Walk P mode a stop policy S T R) (tr : List (Fin b)) (live : R.Reached tr)
    (B0 : 0≤B) (read : Ledger F r→Task F p r→Fin b→Rat)
    (valid : ∀ S t x,0≤read S t x ∧ read S t x≤B) :
    Program.Paid (P:=P) (mode:=mode) (stop:=stop) read S T tr (D.realized tr)
      ((D.score B0 read valid).rawTotal tr) := by
  induction D generalizing tr with
  | finish S =>
    cases live
    exact .finish S
  | frozen S T stopped =>
    change Program.Paid read S T tr S ((Score.zeros B0 (.frozen a T.length)).rawTotal tr)
    rw [Score.zeros_raw B0 _ tr live]
    exact .freeze S T tr stopped
  | move S t T alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [score,Score.rawTotal,realized,dite_eq_left x.property]
      exact Program.Paid.move _ _ _ okay (row.lift x) tr _ _ (ih x tr went)

end Walk
end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid
