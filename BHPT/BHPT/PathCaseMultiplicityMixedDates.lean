module
public import BHPT.PathCaseMultiplicityPaidExperiment
public import BHPT.PathCaseMultiplicityChart

@[expose] public section

/-! Compile one real date chart into its ordinary assignment guards
and its fixed reserve purchases. The reserve does not consume an
additional independent calendar, and every endpoint is billed once. -/
namespace BHPT.PathCase
open Coins Nibble
variable {J k j v : Nat}

def plainDates (d : Fin k→Fin (J+1)) := (List.finRange k).filter (fun i=>decide ((d i).val<J))
def reserveDates (d : Fin k→Fin (J+1)) := (List.finRange k).filter (fun i=>decide (J≤(d i).val))

theorem split_date_count (d : Fin k→Fin (J+1)) :
    (plainDates d).length+(reserveDates d).length=k := by
  have e : (fun i : Fin k=>decide (J≤(d i).val))=(fun i=> !decide ((d i).val<J)) := by
    funext i
    by_cases h : (d i).val<J
    · have e : ¬J≤(d i).val := by omega
      simp [h,e]
    · have e : J≤(d i).val := by omega
      simp [h,e]
  unfold plainDates reserveDates
  rw [e]
  calc
    _ = (List.finRange k).length := by
      let A := List.finRange k
      change (A.filter _).length+(A.filter _).length=A.length
      induction A with
      | nil => rfl
      | cons a A ih =>
        by_cases h : (d a).val<J <;> simp [h] <;> omega
    _ = k := List.length_finRange

def dateSlot (d : Fin k→Fin (J+1)) (i : Fin (plainDates d).length) : Fin J :=
  let u := (plainDates d).get i
  ⟨(d u).val,of_decide_eq_true (List.mem_filter.mp (List.get_mem (plainDates d) i)).2⟩

def dateRoster (d : Fin k→Fin (J+1)) : List (Fin J) := List.ofFn (dateSlot d)

theorem date_roster_length (d : Fin k→Fin (J+1)) :
    (dateRoster d).length=(plainDates d).length := List.length_ofFn

def reserveAsk (d : Fin k→Fin (J+1)) (owner : Fin k→Fin j)
    (label : Fin k→Fin v) (a : Fin j) : Option (Fin v) :=
  (((reserveDates d).filter (fun t=>decide (owner t=a))).head?).map label

theorem reserve_ask_membership (d : Fin k→Fin (J+1)) (owner : Fin k→Fin j)
    (label : Fin k→Fin v) (a : Fin j) :
    (reserveAsk d owner label a).isSome=true ↔ a∈(reserveDates d).map owner := by
  unfold reserveAsk
  let W := (reserveDates d).filter (fun t=>decide (owner t=a))
  have h : ((W.head?).map label).isSome=true ↔ W≠[] := by
    cases W <;> simp
  rw [h]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ h
    have e := List.mem_filter.mp ht
    exact List.mem_map.mpr ⟨t,e.1,of_decide_eq_true e.2⟩
  · rintro h no
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have e : t∈W := List.mem_filter.mpr ⟨ht,decide_eq_true rfl⟩
    rw [no] at e
    cases e

theorem reserve_ask_count (d : Fin k→Fin (J+1)) (owner : Fin k→Fin j)
    (injective : ∀ a b,owner a=owner b→a=b) (label : Fin k→Fin v) :
    ((List.finRange j).countP fun a=>(reserveAsk d owner label a).isSome)=(reserveDates d).length := by
  let ask := fun a=>(reserveAsk d owner label a).isSome
  let B := (reserveDates d).map owner
  have nd : B.Nodup := List.pairwise_map.mpr (((List.nodup_finRange k).filter _).imp
    (fun h q=>h (injective _ _ q)))
  have e : ((List.finRange j).filter ask).Perm B := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange j).filter _) nd).mpr
    intro a
    simp only [List.mem_filter,List.mem_finRange,true_and,ask]
    exact reserve_ask_membership d owner label a
  simpa only [List.countP_eq_length_filter,B,List.length_map] using e.length_eq

variable {u m : Nat} {G : Hypergraph u m} {ι : Type} {B N K : Nat}
  {Rows : List (TrackedRow u m)} {L : List ι}
  {T : ι→ProductTest u m} {U : ι→List (Fin u)} {s lam r uN t rb tb : Rat}
  (C : CalibratedHistorySpec G J B N K Rows L T U s lam r uN t rb tb)

noncomputable def CalibratedHistorySpec.selectOrdinary {q : Rat} (D : C.DemandBook k q) (d : Fin k→Fin (J+1)) :
    C.DemandBook (plainDates d).length q where
  coordinates i := D.coordinates ((plainDates d).get i)
  disjoint i j ne := D.disjoint ((plainDates d).get i) ((plainDates d).get j) (fun e=>ne (Fin.ext ((List.Nodup.getElem_inj ((List.nodup_finRange k).filter _)).mp e)))
  load i H a := D.load i H ((plainDates d).get a)

theorem mixed_dates_pay_once {F : Fin j→AtomPrep.AtomTemplate v g} {V : List (AtomPrep.AtomChoice F)}
    {M rank : Nat} {p q pOrd : Rat}
    (R : ReserveFactory (G:=G) V M rank p q) (H : History G) (q0 : 0≤pOrd) (p0 : 0≤p)
    (D : C.DemandBook k pOrd) (dates : Fin k→Fin (J+1)) (owner : Fin k→Fin j)
    (injective : ∀ a b,owner a=owner b→a=b) (label : Fin k→Fin v)
    (room : 2*p≤pOrd) :
    let O := C.datedSteps q0 (C.selectOrdinary D dates) (dateRoster dates) (date_roster_length dates)
    let ask := reserveAsk dates owner label
    weightedEvent (R.experiment C H) (fun z=>
      passes (O.map BoundedStep.guard) z.1 &&
        passes (((R.plan z.1).steps ask).map BoundedStep.guard) z.2)≤pOrd^k := by
  dsimp only
  apply Rat.le_trans (R.no_extra_reserve_date C q0 (C.selectOrdinary D dates)
    (dateRoster dates) (date_roster_length dates) (reserveAsk dates owner label) p0 H)
  have norm : pOrd^k=pOrd^(plainDates dates).length*pOrd^(reserveDates dates).length := by
    exact (congrArg (fun z : Nat=>pOrd^z) (split_date_count dates).symm).trans
      (rat_power_add _ _ _)
  rw [reserve_ask_count dates owner injective label,norm]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg q0)
  have mono (n : Nat) : (2*p)^n≤pOrd^n := by
    have h0 : 0≤2*p := Rat.mul_nonneg (by decide) p0
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left room (Rat.pow_nonneg h0))
        (Rat.mul_le_mul_of_nonneg_right ih q0)
  exact mono _

end BHPT.PathCase
