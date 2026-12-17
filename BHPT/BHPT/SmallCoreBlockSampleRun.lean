module
public import BHPT.SmallCoreBlockLoadCaps

@[expose] public section

/-! Build the expanding sample's actual draw tree from the
load-capped block state, with no separate assignment or mask law. -/
namespace BHPT.SmallCore.BlockEligibility.Chronology
open SafePairs LoadCaps
variable {F : Family b} {r p : Nat}

structure Task (F : Family b) (p r : Nat) where
  read : SampleFactorial.Site b p
  original : Fin (F read.guest).order
  increment : Fin r→Nat
  active : List (Fin r)
  cap : Fin r→Nat

structure Ledger (F : Family b) (r : Nat) where
  block : State F
  usage : Bank r b

def Task.base (P : SampleFactorial.PoolLayout b p) (t : Task F p r) : List (Fin b) :=
  (List.finRange b).filter (fun x => P.allows t.read.guest t.read.pool x)

theorem Task.base_nodup (P : SampleFactorial.PoolLayout b p) (t : Task F p r) :
    (t.base P).Nodup := (List.nodup_finRange _).filter _

theorem Task.base_condition (P : SampleFactorial.PoolLayout b p) (t : Task F p r)
    (x : Fin b) : x∈t.base P↔P.allows t.read.guest t.read.pool x=true := by
  simp [Task.base,List.mem_finRange]

noncomputable def options (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (S : Ledger F r) (t : Task F p r) : List (Fin b) :=
  S.block.offered t.read.guest t.original mode (t.base P) (guard S.usage t.active t.cap)

theorem options_nodup (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (S : Ledger F r) (t : Task F p r) : (options P mode S t).Nodup :=
  S.block.offered_nodup _ _ _ _ _ (t.base_nodup P)

theorem option_in_mask (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (S : Ledger F r) (t : Task F p r) (x : Fin b) (here : x∈options P mode S t) :
    P.allows t.read.guest t.read.pool x=true :=
  (t.base_condition P x).mp ((S.block.allowed_iff _ _ _ _ _ _).mp here).1

def ready (P : SampleFactorial.PoolLayout b p) (mode : Mode b) (S : Ledger F r) (t : Task F p r) : Prop :=
  t.original∉S.block.live t.read.guest ∧ P.minDenom t.read.pool≤(options P mode S t).length

noncomputable def one (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (S : Ledger F r) (t : Task F p r) (pay : ready P mode S t)
    (a : {x // x∈options P mode S t}) :
    PaidStep S.block t.read.guest t.original a.val S.usage t.increment :=
  accept S.block t.read.guest t.original mode (t.base P) S.usage a.val t.increment t.active t.cap pay.1 a.property

noncomputable def next (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (S : Ledger F r) (t : Task F p r) (pay : ready P mode S t)
    (a : {x // x∈options P mode S t}) : Ledger F r :=
  let A := one P mode S t pay a
  ⟨A.recorded.next,A.bank⟩

inductive Trace (P : SampleFactorial.PoolLayout b p) (mode : Mode b) :
    Ledger F r→List (Task F p r)→List (Fin b)→Ledger F r→Prop
  | done (S : Ledger F r) : Trace P mode S [] [] S
  | step (S : Ledger F r) (t : Task F p r) (L : List (Task F p r))
      (pay : ready P mode S t) (a : {x // x∈options P mode S t})
      (tr : List (Fin b)) (endS : Ledger F r) :
    Trace P mode (next P mode S t pay a) L tr endS→Trace P mode S (t::L) (a.val::tr) endS

theorem actual_tree (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (I : Ledger F r→List (Task F p r)→Prop)
    (available : ∀ S t L,I S (t::L)→ready P mode S t)
    (preserve : ∀ S t L (ok : ready P mode S t) (a : {x // x∈options P mode S t}),
      I S (t::L)→I (next P mode S t ok a) L)
    (S : Ledger F r) (L : List (Task F p r)) (initial : I S L) :
    ∃ R : ForestRun b L.length,SampleFactorial.actualLayout P R (L.map Task.read) ∧
      ∀ tr,R.Reached tr→∃ endS,Trace P mode S L tr endS ∧ I endS [] := by
  induction L generalizing S with
  | nil =>
    refine ⟨.finished,trivial,?_⟩
    intro tr h
    cases h
    exact ⟨S,.done _,initial⟩
  | cons t L ih =>
    let A := options P mode S t
    have fits := available S t L initial
    have pos : 0<A.length := Nat.lt_of_lt_of_le (P.pos t.read.pool) fits.2
    have sub (a : {x // x∈A}) :
        ∃ R : ForestRun b L.length,SampleFactorial.actualLayout P R (L.map Task.read) ∧
          ∀ tr,R.Reached tr→∃ endS,Trace P mode (next P mode S t fits a) L tr endS ∧ I endS [] :=
      ih (next P mode S t fits a) (preserve S t L fits a initial)
    let branch := fun a => Classical.choose (sub a)
    refine ⟨.draw A pos (options_nodup P mode S t) branch,⟨fits.2,option_in_mask P mode S t,
      fun a => (Classical.choose_spec (sub a)).1⟩,?_⟩
    intro tr reached
    cases reached with
    | @step _ _ _ _ _ a tr goes =>
      obtain ⟨endS,chain,inv⟩ := (Classical.choose_spec (sub a)).2 tr goes
      exact ⟨endS,.step _ _ _ fits a _ _ chain,inv⟩

namespace Trace
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {S endS : Ledger F r} {L : List (Task F p r)} {tr : List (Fin b)}

theorem paid_originals (R : Trace P mode S L tr endS) (paid : S.block.Reserved)
    (unique : S.block.DistinctOriginal) :
    endS.block.Reserved ∧ endS.block.DistinctOriginal := by
  induction R with
  | done _ => exact ⟨paid,unique⟩
  | step current t L legal a tr dest rem ih =>
    let record := (one P mode current t legal a).recorded
    exact ih (record.reservation_kept paid) (record.originals_stay_distinct paid unique)

theorem total_charge (R : Trace P mode S L tr endS) (j : Fin r) :
    total endS.usage j=total S.usage j+mass L (fun t => t.increment j) := by
  induction R with
  | done _ => simp [mass]
  | step current t L legal a tr dest rem ih =>
    rw [ih]
    change total (updated current.usage a.val t.increment) j+_ = _
    rw [total_updated]
    simp only [mass,List.map_cons,List.sum_cons,Nat.add_assoc]

end Trace
end BHPT.SmallCore.BlockEligibility.Chronology
