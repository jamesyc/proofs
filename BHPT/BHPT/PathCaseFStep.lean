module
public import BHPT.PathCaseFMenuDebits
public import BHPT.PathCaseFCorrection

@[expose] public section

/-! One real discrepancy-correction step pays a named path, has
exact local edge conservation, and changes precisely the chosen
positive/negative sites. An ordinary step preserves every value. -/

namespace BHPT.PathCase
open SmallCore
variable {v : Nat}

def correctionDebt (d : Fin v→Int) : Nat :=
  ((List.finRange v).map (fun x => (d x).natAbs)).sum

private theorem sum_perm (f : α→Nat) {A B : List α} (h : A.Perm B) :
    (A.map f).sum=(B.map f).sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y S => simp [Nat.add_left_comm]
  | trans h k ih jh => exact ih.trans jh

theorem debt_decreases (d e : Fin v→Int) (u w : Fin v) (uw : u≠w)
    (pos : 2≤d u) (neg : d w≤-2)
    (step : ∀ x, e x = d x-(if x=u then 2 else if x=w then -2 else 0)) :
    correctionDebt e+4=correctionDebt d := by
  let H := Hall.without (List.finRange v) [u,w]
  have eH : ([u,w]++H).Perm (List.finRange v) :=
    Hall.perm_without (List.nodup_finRange _) (by simp [uw]) (fun _ _ => List.mem_finRange _)
  have e₁ := sum_perm (fun x => (d x).natAbs) eH
  have e₂ := sum_perm (fun x => (e x).natAbs) eH
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons] at e₁ e₂
  have e₃ : (H.map (fun x => (d x).natAbs)).sum=(H.map (fun x => (e x).natAbs)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have h := (Hall.mem_without.mp hx).2
    have hu : x≠u := fun m => h (by simp [m])
    have hw : x≠w := fun m => h (by simp [m])
    rw [step x,ite_eq_right hu,ite_eq_right hw,Int.sub_zero]
  unfold correctionDebt
  rw [←e₁,←e₂,←e₃]
  have eu : e u=d u-2 := by simp [step]
  have ew : e w=d w+2 := by simp [step,uw.symm,Int.sub_eq_add_neg]
  rw [eu,ew]
  have h := FPattern.correction_decreases (d u) (d w) pos neg
  omega

variable {G : Graph v}

theorem Run.exact_remove (R : Run G k) :
    G.edges.Perm ((GraphRemainder G R.edges).edges++R.edges) :=
  (List.perm_append_comm.trans (Hall.perm_without G.nodup R.edges_distinct R.edges_sub)).symm

namespace FPattern

theorem forced_in_fixed (p : FPattern) {i j : Fin 12}
    (a : p.positive=some i) (b : p.negative=some j) :
    i∈p.fixedList ∧ j∈p.fixedList := by
  simp [fixed_mem,fixed,a,b]

theorem endpoint_in_fixed (p : FPattern) :
    (0:Fin 12)∈p.fixedList ∧ (11:Fin 12)∈p.fixedList := by
  simp [fixed_mem,fixed]

theorem forced_distinct (p : FPattern) {i j : Fin 12}
    (a : p.positive=some i) (b : p.negative=some j) :
    i≠j ∧ i≠0 ∧ i≠11 ∧ j≠0 ∧ j≠11 := by
  cases p <;> simp [positive,negative] at a b
  all_goals subst i; subst j; decide

private theorem affects (p : FPattern) (s : Fin v→Bool) (R : Run G 11) (swap : Bool)
    (sides : ∀ t,s (R.site t)=(p.side t != swap)) (P Q : List (Fin v × Fin v))
    (x : Fin v) :
    FDiscrepancy s (GraphRemainder G R.edges) P Q x =
      FDiscrepancy s G P ((R.site 0,R.site (Fin.last 11))::Q) x -
        (if ∃ t,R.site t=x ∧ p.positive=some t then 2
          else if ∃ t,R.site t=x ∧ p.negative=some t then -2 else 0) := by
  classical
  by_cases z : ∃ i,R.site i=x
  · obtain ⟨i,rfl⟩ := z
    have a (j : Fin 12) : R.site j=R.site i ↔ j=i := ⟨R.inj,congrArg R.site⟩
    have b (q : Option (Fin 12)) : (∃ t,R.site t=R.site i ∧ q=some t) ↔ q=some i := by
      simp [a]
    simp only [b]
    exact payF_on_site s R P Q p swap sides R.exact_remove i
  · have n : ∀ i,x≠R.site i := fun i h => z ⟨i,h.symm⟩
    rw [ite_eq_right (fun ⟨i,h,_⟩ => z ⟨i,h⟩),ite_eq_right (fun ⟨i,h,_⟩ => z ⟨i,h⟩),Int.sub_zero]
    exact payF_off_site s R P Q x n R.exact_remove

theorem pays_correction (p : FPattern) (s : Fin v→Bool) (R : Run G 11) (swap : Bool)
    (sides : ∀ t,s (R.site t)=(p.side t != swap)) (P Q : List (Fin v × Fin v))
    {i j : Fin 12} (pi : p.positive=some i) (nj : p.negative=some j) (x : Fin v) :
    FDiscrepancy s (GraphRemainder G R.edges) P Q x =
      FDiscrepancy s G P ((R.site 0,R.site (Fin.last 11))::Q) x -
        (if x=R.site i then 2 else if x=R.site j then -2 else 0) := by
  classical
  have r := p.affects s R swap sides P Q x
  have a : (∃ t,R.site t=x ∧ p.positive=some t) ↔ x=R.site i := by simp [pi,eq_comm]
  have b : (∃ t,R.site t=x ∧ p.negative=some t) ↔ x=R.site j := by simp [nj,eq_comm]
  simpa only [a,b] using r

theorem pays_ordinary (p : FPattern) (s : Fin v→Bool) (R : Run G 11) (swap : Bool)
    (sides : ∀ t,s (R.site t)=(p.side t != swap)) (P Q : List (Fin v × Fin v))
    (pi : p.positive=none) (nj : p.negative=none) (x : Fin v) :
    FDiscrepancy s (GraphRemainder G R.edges) P Q x =
      FDiscrepancy s G P ((R.site 0,R.site (Fin.last 11))::Q) x := by
  have r := p.affects s R swap sides P Q x
  simpa [pi,nj] using r

/-- Complete an actual fixed named correction word from the live
menu and consume exactly its edges. The old/new discrepancy is on
the actual retained original request list. -/
theorem choose_and_pay (p : FPattern) (G : Graph v) (P Q : List (Fin v × Fin v))
    (a : Fin 12→Fin v) (inj : ∀ x∈p.fixedList,∀ y∈p.fixedList,a x=a y→x=y)
    (free s : Fin v→Bool) (swap : Bool)
    (fixedSide : ∀ i∈p.fixedList,s (a i)=(p.side i != swap))
    (room : ∀ i∉p.fixedList,∀ Y : List (Fin v),Y.Nodup→Y.length≤2 →
      12<(PathMenu.eligible G (p.legalFree free s swap) i Y).length)
    {i j : Fin 12} (pi : p.positive=some i) (nj : p.negative=some j) :
    ∃ R : Run G 11,
      (∀ k∈p.fixedList,R.site k=a k) ∧
      (∀ k∉p.fixedList,free (R.site k)=true) ∧
      G.edges.Perm ((GraphRemainder G R.edges).edges++R.edges) ∧
      ∀ x,
        FDiscrepancy s (GraphRemainder G R.edges) P Q x =
          FDiscrepancy s G P ((a 0,a 11)::Q) x -
            (if x=a i then 2 else if x=a j then -2 else 0) := by
  obtain ⟨R,F,S,w⟩ := p.select_walk G a inj free s swap fixedSide room
  refine ⟨R,F,S,R.exact_remove,fun x => ?_⟩
  have b := p.pays_correction s R swap w P Q pi nj x
  have c := p.endpoint_in_fixed
  have d := p.forced_in_fixed pi nj
  change FDiscrepancy s (GraphRemainder G R.edges) P Q x =
    FDiscrepancy s G P ((R.site 0,R.site 11)::Q) x -
      (if x=R.site i then 2 else if x=R.site j then -2 else 0) at b
  rwa [F 0 c.1,F 11 c.2,F i d.1,F j d.2] at b

end FPattern
end BHPT.PathCase
