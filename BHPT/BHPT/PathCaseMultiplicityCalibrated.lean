module
public import BHPT.PathCaseMultiplicityHistoryFloor
public import BHPT.NibbleFractionalCertificates

@[expose] public section

/-! This law is generated from the original fractional weights,
not from separate matching constructions for each requested label.
All chronological guards use the same current state and raw tape. -/
namespace BHPT.PathCase
open BHPT.Nibble BHPT.Coins BHPT.Binary
variable {v m : Nat} {G : Hypergraph v m} {ι : Type}
variable {J B N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {s lam r u t rb tb : Rat}

structure CalibratedHistorySpec (G : Hypergraph v m) (J B N K : Nat)
    (Rows : List (TrackedRow v m)) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (s lam r u t rb tb : Rat) where
  B1 : 1≤B
  N2 : 2≤N
  rank : ∀ e,(G.support e).length=B
  s0 : 0<s
  s1 : s≤1
  err0 : 0≤r+rb
  weight : Fin m→Rat
  ready : ∀ i : Fin J,∀ S : State G,RowsStable S Rows s B i.val (r+rb) →
    ∃ A : AtRound S B s ι Rows L T U N K r u t rb tb,
      A.mark=calibratedMark S weight lam (residualTime s B i.val)

namespace CalibratedHistorySpec
variable (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)

noncomputable def cert (i : Fin J) (S : State G) :
    Option (AtRound S B s ι Rows L T U N K r u t rb tb) := by
  classical
  exact if h : RowsStable S Rows s B i.val (r+rb) then some (Classical.choose (C.ready i S h)) else none

theorem cert_hit (i : Fin J) (S : State G) (h : RowsStable S Rows s B i.val (r+rb)) :
    C.cert i S=some (Classical.choose (C.ready i S h)) := by
  simp only [cert,dite_eq_left h]

noncomputable def p (i : Fin J) (H : History G) : Address v m→Rat :=
  match C.cert i H.1 with
  | none => fun _=>0
  | some A => roundLaw H.1 A.mark s

theorem legal (i : Fin J) (H : History G) (x : Address v m) : 0≤C.p i H x ∧ C.p i H x≤1 := by
  unfold p
  cases h : C.cert i H.1 with
  | none => exact ⟨Rat.le_refl,(by decide : (0:Rat)≤1)⟩
  | some A => exact calibrated_law H.1 A.mark s C.s0 A.legal A.cap x

theorem proposal_exact (i : Fin J) (H : History G) (x : Fin m)
    (inv : RowsStable H.1 Rows s B i.val (r+rb)) :
    C.p i H (.inl x)=calibratedMark H.1 C.weight lam (residualTime s B i.val) x := by
  unfold p
  rw [C.cert_hit i H.1 inv]
  change (Classical.choose (C.ready i H.1 inv)).mark x=_
  rw [Classical.choose_spec (C.ready i H.1 inv)]

noncomputable def admissible (i : Fin J) (H H' : History G) : Bool :=
  match C.cert i H.1,H'.2 with
  | some A,ω::_=> !roundFail H.1 (C.p i H) A.watch.watches ω
  | _,_=>false

noncomputable def stockStep (i : Fin J) : BoundedStep (History G) :=
  boundedHistoryRound (C.p i) (C.legal i) [] List.Pairwise.nil 1 (by decide)
    (fun _ _ h=>nomatch h) (C.admissible i)

theorem stock_trial (i : Fin J) (H : History G) :
    (C.stockStep i).trial H=
      (weightedTape (C.p i H) (addresses v m)).map (fun a=>(nextHistory H a.1,a.2)) := rfl

theorem stock_guard (i : Fin J) (H : History G) (ω : Address v m→Bool) :
    (C.stockStep i).guard H (nextHistory H ω)=C.admissible i H (nextHistory H ω) := rfl

theorem stock_step_floor (i : Fin J) (H : History G)
    (inv : RowsStable H.1 Rows s B i.val (r+rb)) :
    1-1/(N:Rat)≤(((C.stockStep i).trial H).map fun a=>
      if (C.stockStep i).guard H a.1 then a.2 else 0).sum := by
  let A := Classical.choose (C.ready i H.1 inv)
  have eq : C.cert i H.1=some A := C.cert_hit i H.1 inv
  have p_eq : C.p i H=roundLaw H.1 A.mark s := by unfold p; rw [eq]
  rw [C.stock_trial,List.map_map]
  change _≤((weightedTape (C.p i H) (addresses v m)).map (fun a=>if
    (C.stockStep i).guard H (nextHistory H a.1) then a.2 else 0)).sum
  have e (a : (Address v m→Bool)×Rat) :
      (C.stockStep i).guard H (nextHistory H a.1)=
        !roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches a.1 := by
    rw [C.stock_guard,admissible,eq,p_eq]
    rfl
  have test : (fun a : (Address v m→Bool)×Rat => if
      (C.stockStep i).guard H (nextHistory H a.1) then a.2 else 0) =
      (fun a=>if !roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches a.1 then a.2 else 0) := by
    funext a
    rw [e a]
  rw [test,p_eq]
  exact surviving_round_floor H.1 B N K C.B1 C.N2 C.rank s C.s0 C.s1 Rows L T U r u t rb tb A

theorem stock_step_valid (i : Fin J) (H : History G)
    (inv : RowsStable H.1 Rows s B i.val (r+rb))
    (a : History G×Rat) (mem : a∈(C.stockStep i).trial H)
    (pass : (C.stockStep i).guard H a.1=true) :
    RowsStable a.1.1 Rows s B (i.val+1) (r+rb) := by
  let A := Classical.choose (C.ready i H.1 inv)
  have eq : C.cert i H.1=some A := C.cert_hit i H.1 inv
  have p_eq : C.p i H=roundLaw H.1 A.mark s := by unfold p; rw [eq]
  rw [C.stock_trial] at mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  rw [C.stock_guard,admissible,eq,p_eq] at pass
  change (!roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches x.1)=true at pass
  have good : roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches x.1=false := by
    cases h : roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches x.1 <;> simp [h] at pass ⊢
  exact (calibrated_round_receipt H.1 B N K i.val s C.s0 C.s1 Rows L T U r u t rb tb C.err0
    A inv x.1 good).1

theorem proposal_cap (i : Fin J) (H : History G) (A : List (Fin m))
    (_lam0 : 0≤lam) (cap : Rat) (c0 : 0≤cap)
    (bound : lam/residualTime s B i.val≤cap)
    (nonneg : ∀ e,0≤C.weight e) :
    (A.map (fun e=>C.p i H (.inl e))).sum≤cap*(A.map C.weight).sum := by
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro e _
  classical
  by_cases inv : RowsStable H.1 Rows s B i.val (r+rb)
  · rw [C.proposal_exact i H e inv]
    unfold calibratedMark
    split
    · have q := Rat.mul_le_mul_of_nonneg_right bound (nonneg e)
      simpa only [Rat.div_def,←Rat.mul_assoc,Rat.mul_comm (C.weight e)] using q
    · exact Rat.mul_nonneg c0 (nonneg e)
  · unfold p cert
    rw [dite_eq_right inv]
    exact Rat.mul_nonneg c0 (nonneg e)

noncomputable def steps : List (BoundedStep (History G)) :=
  (List.finRange J).map C.stockStep

theorem steps_length : C.steps.length=J := by simp [steps]

theorem step_at (j : Nat) (a : BoundedStep (History G)) (ha : C.steps[j]?=some a) :
    ∃ i : Fin J,i.val=j ∧ a=C.stockStep i := by
  have lt : j<C.steps.length := List.getElem?_eq_some_iff.mp ha |>.1
  have ltJ : j<J := by rwa [C.steps_length] at lt
  let i : Fin J := ⟨j,ltJ⟩
  have e : C.steps[j]=C.stockStep i := by simp [steps,i]
  rw [List.getElem?_eq_getElem lt,e] at ha
  exact ⟨i,rfl,(Option.some.inj ha).symm⟩

theorem complete_ordinary_floor (H : History G)
    (init : RowsStable H.1 Rows s B 0 (r+rb)) :
    (1-1/(N:Rat))^J≤survivingMass C.steps H := by
  have p : 0<(N:Rat) := Rat.natCast_pos.mpr (by have e := C.N2; omega)
  have one : (1:Rat)/(N:Rat)≤1 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.one_mul]
    have h : 1≤N := Nat.le_trans (by decide : 1≤2) C.N2
    exact Rat.natCast_le_natCast.mpr h
  have q : 0≤1-1/(N:Rat) := by grind
  have e : (1-1/(N:Rat))^J=(1-1/(N:Rat))^C.steps.length := by rw [C.steps_length]
  rw [e]
  apply surviving_mass_floor_on C.steps H _ q (fun k H=>RowsStable H.1 Rows s B k (r+rb)) 0 init
  · intro n a ha h live
    obtain ⟨i,hi,rfl⟩ := C.step_at n a ha
    exact C.stock_step_floor i h (by simpa [hi] using live)
  · intro n a ha h live z hz ok
    obtain ⟨i,hi,rfl⟩ := C.step_at n a ha
    have e := C.stock_step_valid i h (by simpa [hi] using live) z hz ok
    simpa [hi] using e

end CalibratedHistorySpec
end BHPT.PathCase
