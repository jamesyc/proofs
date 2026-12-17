module
public import BHPT.PathCaseFStep

@[expose] public section

/-! The particular correction word is chosen from the two endpoint
sides and the common correction side. It does not assume a path
already has the desired orientation. Reversing the endpoint order
only changes the trace order, not the signed request. -/

namespace BHPT.PathCase.FPattern
variable {v : Nat}

structure CorrectionMode (s : Fin v→Bool) (a b u w : Fin v) where
  pattern : FPattern
  rev : Bool
  pos : Fin 12
  neg : Fin 12
  positive : pattern.positive=some pos
  negative : pattern.negative=some neg
  startSide : s (if rev then b else a)=(pattern.side 0 != s u)
  stopSide : s (if rev then a else b)=(pattern.side 11 != s u)
  firstSide : s u=(pattern.side pos != s u)
  secondSide : s w=(pattern.side neg != s u)

def correctionShape (u a b : Bool) : FPattern × Bool × Fin 12 × Fin 12 :=
  if a=b then
    if a=u then (.correctionMinus,false,7,3) else (.correctionPlus,false,2,6)
  else (.correctionAcross,a != u,8,4)

theorem correctionShape_ok :
    ∀ (u a b : Bool), let d := correctionShape u a b
      d.1.positive=some d.2.2.1 ∧ d.1.negative=some d.2.2.2 ∧
      (if d.2.1 then b else a)=(d.1.side 0 != u) ∧
      (if d.2.1 then a else b)=(d.1.side 11 != u) ∧
      u=(d.1.side d.2.2.1 != u) ∧ u=(d.1.side d.2.2.2 != u) := by decide

def corrections (s : Fin v→Bool) (a b u w : Fin v) (side : s u=s w) :
    CorrectionMode s a b u w := by
  let d := correctionShape (s u) (s a) (s b)
  obtain ⟨pos,neg,start,stop,x,y⟩ := correctionShape_ok (s u) (s a) (s b)
  have f : s (if d.2.1 then b else a) = (if d.2.1 then s b else s a) := by split <;> rfl
  have g : s (if d.2.1 then a else b) = (if d.2.1 then s a else s b) := by split <;> rfl
  exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2,pos,neg,f.trans start,g.trans stop,x,side.symm.trans y⟩

namespace CorrectionMode

variable {s : Fin v→Bool} {a b u w : Fin v} (M : CorrectionMode s a b u w)

def start : Fin v := if M.rev then b else a
def stop : Fin v := if M.rev then a else b

def fixedImage (i : Fin 12) : Fin v :=
  if i=0 then M.start else if i=11 then M.stop else if i=M.pos then u else w

@[simp] theorem at_start : M.fixedImage 0=M.start := by simp [fixedImage]

@[simp] theorem at_stop : M.fixedImage 11=M.stop := by
  have q : (11:Fin 12)≠0 := by decide
  simp [fixedImage,q]

@[simp] theorem at_pos : M.fixedImage M.pos=u := by
  have d := M.pattern.forced_distinct M.positive M.negative
  simp [fixedImage,d.2.1,d.2.2.1]

@[simp] theorem at_neg : M.fixedImage M.neg=w := by
  have d := M.pattern.forced_distinct M.positive M.negative
  simp [fixedImage,d.1.symm,d.2.2.2.1,d.2.2.2.2]

theorem name (i : Fin 12) : i∈M.pattern.fixedList ↔ i=0∨i=11∨i=M.pos∨i=M.neg := by
  rw [fixed_mem,fixed,M.positive,M.negative]
  simp only [Bool.or_eq_true_iff,beq_iff_eq,Option.some.injEq]
  constructor <;> grind

theorem fixed_sides (i : Fin 12) (h : i∈M.pattern.fixedList) :
    s (M.fixedImage i)=(M.pattern.side i != s u) := by
  rcases (M.name i).mp h with rfl|rfl|rfl|rfl
  · rw [M.at_start]; exact M.startSide
  · rw [M.at_stop]; exact M.stopSide
  · rw [M.at_pos]; exact M.firstSide
  · rw [M.at_neg]; exact M.secondSide

theorem fixed_inj (A : a≠b) (B : a≠u) (C : a≠w) (D : b≠u) (E : b≠w) (F : u≠w) :
    ∀ i∈M.pattern.fixedList,∀ j∈M.pattern.fixedList, M.fixedImage i=M.fixedImage j→i=j := by
  have h1 : M.start≠M.stop := by
    unfold start stop
    cases h : M.rev <;> simp [A,A.symm]
  have h2 : M.start≠u := by unfold start; split <;> assumption
  have h3 : M.start≠w := by unfold start; split <;> assumption
  have h4 : M.stop≠u := by unfold stop; split <;> assumption
  have h5 : M.stop≠w := by unfold stop; split <;> assumption
  intro i hi j hj e
  rcases (M.name i).mp hi with rfl|rfl|rfl|rfl <;>
    rcases (M.name j).mp hj with rfl|rfl|rfl|rfl <;>
    simp only [at_start,at_stop,at_pos,at_neg] at e <;> grind

theorem request_same (G : Graph v) (P Q : List (Fin v × Fin v)) (x : Fin v) :
    FDiscrepancy s G P ((M.start,M.stop)::Q) x =
      FDiscrepancy s G P ((a,b)::Q) x := by
  unfold start stop
  cases h : M.rev
  · rfl
  · simp [FDiscrepancy,signedJobs,signedEndpoints_comm]

/-- Actual chosen correction run and paid remainder, for any
available original endpoint pair disjoint from the two correction
sites. The exact discrepancy is computed on the original pair,
not on a changed guest or a conditional expected count. -/
theorem install (G : Graph v) (P Q : List (Fin v × Fin v))
    (free : Fin v→Bool) (A : a≠b) (B : a≠u) (C : a≠w) (D : b≠u) (E : b≠w) (F : u≠w)
    (room : ∀ i∉M.pattern.fixedList,∀ Y : List (Fin v),Y.Nodup→Y.length≤2 →
      12<(PathMenu.eligible G (M.pattern.legalFree free s (s u)) i Y).length) :
    ∃ R : Run G 11,
      R.site 0=M.start ∧ R.site 11=M.stop ∧ R.site M.pos=u ∧ R.site M.neg=w ∧
      (∀ i∉M.pattern.fixedList,free (R.site i)=true) ∧
      G.edges.Perm ((GraphRemainder G R.edges).edges++R.edges) ∧
      ∀ x,
        FDiscrepancy s (GraphRemainder G R.edges) P Q x =
          FDiscrepancy s G P ((a,b)::Q) x-(if x=u then 2 else if x=w then -2 else 0) := by
  obtain ⟨R,fix,Fr,exactE,dis⟩ := M.pattern.choose_and_pay G P Q M.fixedImage
    (M.fixed_inj A B C D E F) free s (s u) M.fixed_sides room M.positive M.negative
  have q := M.pattern.endpoint_in_fixed
  have w := M.pattern.forced_in_fixed M.positive M.negative
  refine ⟨R,(fix 0 q.1).trans M.at_start,(fix 11 q.2).trans M.at_stop,
    (fix M.pos w.1).trans M.at_pos,(fix M.neg w.2).trans M.at_neg,Fr,exactE,?_⟩
  intro x
  rw [dis x,M.at_start,M.at_stop,M.at_pos,M.at_neg,M.request_same]

end CorrectionMode
end BHPT.PathCase.FPattern
