module
public import BHPT.PathCaseMultiplicityCalibrated
public import BHPT.PathCaseMultiplicityDateUnion

@[expose] public section

/-! Every genuinely admissible tape history gives the original score
and row exchange bounds. The old existential output is not used to
fill a hole with a different matching. -/
namespace BHPT.PathCase
open Coins Nibble Binary
variable {S : Type}

theorem checked_trajectory_score (T : List (BoundedStep S)) (x : S)
    (ρ A B : Rat) (ρ0 : 0≤ρ) (ρ1 : ρ≤1) (A0 : 0≤A)
    (support score : S→Rat) (Inv : Nat→S→Prop) (k : Nat) (live : Inv k x)
    (step : ∀ i c,T[i]?=some c→∀ x,Inv (k+i) x→∀ y∈c.trial x,c.guard x y.1=true→
      Inv (k+i+1) y.1 ∧ support y.1≤ρ*support x+A ∧ Box (score y.1-score x) B)
    (z : List S×Rat) (hz : z∈histories (T.map BoundedStep.trial) x)
    (ok : passes (T.map BoundedStep.guard) z.1=true)
    (y : S) (last : z.1.getLast?=some y) :
    Inv (k+T.length) y ∧ support y≤ρ^T.length*support x+(T.length:Rat)*A ∧
      Box (score y-score x) ((T.length:Rat)*B) := by
  induction T generalizing k x z y with
  | nil =>
    have e := List.mem_singleton.mp hz
    have f : x=y := Option.some.inj (by simpa [e] using last)
    subst y
    rw [List.length_nil,Nat.add_zero,Rat.pow_zero,Rat.one_mul,show ((0:Nat):Rat)=(0:Rat) by rfl,Rat.zero_mul,Rat.add_zero,Rat.zero_mul,Rat.sub_self]
    exact ⟨live,Rat.le_refl,⟨Rat.le_refl,Rat.le_refl⟩⟩
  | cons c T ih =>
    obtain ⟨w,hw,hwz⟩ := List.mem_flatMap.mp hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hwz
    have root := histories_root (T.map BoundedStep.trial) w.1 d hd
    have base := passes_step x w.1 d.1 root c.guard (T.map BoundedStep.guard)
    change passes (c.guard::T.map BoundedStep.guard) (x::d.1)=true at ok
    rw [base,Bool.and_eq_true_iff] at ok
    obtain ⟨localOk,h1,h2⟩ := step 0 c rfl x (by simpa using live) w hw ok.1
    have tlast : d.1.getLast?=some y := by
      cases h : d.1 with
      | nil => simp [h] at root
      | cons a D => simpa only [h,List.getLast?_cons_cons] using last
    have next : ∀ i e,T[i]?=some e→∀ z,Inv (k+1+i) z→
        ∀ w∈e.trial z,e.guard z w.1=true→
          Inv (k+1+i+1) w.1 ∧ support w.1≤ρ*support z+A ∧ Box (score w.1-score z) B := by
      intro i e he z hz u hu ok
      have z := step (i+1) e he z (by simpa [Nat.add_assoc,Nat.add_comm 1 i] using hz) u hu ok
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using z
    obtain ⟨h,a,b⟩ := ih w.1 (k+1) (by simpa using localOk) next d hd ok.2 y tlast
    have u := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg (n:=T.length) ρ0)
    have l := Rat.mul_le_mul_of_nonneg_right (rat_pow_le_one ρ0 ρ1 T.length) A0
    have e := b.add h2
    refine ⟨by simpa [Nat.add_assoc,Nat.add_comm 1 T.length] using h,?_,?_⟩
    · rw [List.length_cons,Rat.pow_succ,Rat.natCast_add]
      grind
    · have eq : (score y-score w.1)+(score w.1-score x)=score y-score x := by grind
      rw [eq] at e
      rw [List.length_cons,Rat.natCast_add]
      have w : (T.length:Rat)*B+B=((T.length:Rat)+1)*B := by grind
      rwa [w] at e

namespace CalibratedHistorySpec
variable {v m : Nat} {G : Hypergraph v m} {ι : Type}
variable {J B N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {s lam r u t rb tb : Rat}
    (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)

theorem stock_step_receipt (i : Fin J) (H : History G)
    (inv : RowsStable H.1 Rows s B i.val (r+rb))
    (a : History G×Rat) (mem : a∈(C.stockStep i).trial H)
    (pass : (C.stockStep i).guard H a.1=true) :
    RowsStable a.1.1 Rows s B (i.val+1) (r+rb) ∧
      ∀ g∈L,(activeOn a.1.1 (U g):Rat)≤s*(activeOn H.1 (U g):Rat)+u ∧
        Box (referenceTest (freezeTest a.1.1 (T g))-referenceTest (freezeTest H.1 (T g))) (t+tb) := by
  let A := Classical.choose (C.ready i H.1 inv)
  have eq : C.cert i H.1=some A := C.cert_hit i H.1 inv
  have p_eq : C.p i H=roundLaw H.1 A.mark s := by unfold p; rw [eq]
  rw [C.stock_trial] at mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  rw [C.stock_guard,admissible,eq,p_eq] at pass
  change (!roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches x.1)=true at pass
  have good : roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches x.1=false := by
    cases h : roundFail H.1 (roundLaw H.1 A.mark s) A.watch.watches x.1 <;> simp [h] at pass ⊢
  exact calibrated_round_receipt H.1 B N K i.val s C.s0 C.s1 Rows L T U r u t rb tb
    C.err0 A inv x.1 good

theorem stock_history_score (u0 : 0≤u) (z : List (History G)×Rat)
    (hz : z∈histories (C.steps.map BoundedStep.trial) (initial G,[]))
    (ok : passes (C.steps.map BoundedStep.guard) z.1=true)
    (y : History G) (last : z.1.getLast?=some y) (g : ι) (hg : g∈L) :
    (activeOn y.1 (U g):Rat)≤s^J*(U g).length+(J:Rat)*u ∧
      Box (referenceTest (freezeTest y.1 (T g))-referenceTest (T g)) ((J:Rat)*(t+tb)) := by
  let I := fun k (H : History G)=>RowsStable H.1 Rows s B k (r+rb)
  have start : I 0 (initial G,[]) := by
    intro a ha
    exact stock_row_initial G a.1 a.2 s B (r+rb)
  have hop (n : Nat) (c : BoundedStep (History G)) (hc : C.steps[n]?=some c) (H : History G) (inv : I (0+n) H)
      (a : History G×Rat) (ha : a∈c.trial H) (ok : c.guard H a.1=true) :
      I (0+n+1) a.1 ∧ (activeOn a.1.1 (U g):Rat)≤s*(activeOn H.1 (U g):Rat)+u ∧
      Box (referenceTest (freezeTest a.1.1 (T g))-referenceTest (freezeTest H.1 (T g))) (t+tb) := by
    obtain ⟨i,e,rfl⟩ := C.step_at n c hc
    have h := C.stock_step_receipt i H (by simpa [I,e] using inv) a ha ok
    exact ⟨by simpa [I,e] using h.1,h.2 g hg⟩
  have proof := checked_trajectory_score C.steps (initial G,[]) s u (t+tb) (Rat.le_of_lt C.s0) C.s1 u0
    (fun H=> (activeOn H.1 (U g):Rat)) (fun H=>referenceTest (freezeTest H.1 (T g))) I
    0 start hop z hz ok y last
  have live := proof.2.1
  have score := proof.2.2
  rw [C.steps_length,activeOn_initial G (U g)] at live
  rw [C.steps_length,initial_test_reference G (T g)] at score
  exact ⟨live,score⟩

end CalibratedHistorySpec

end BHPT.PathCase
