module
public import BHPT.OrientationModel

@[expose] public section

namespace BHPT.Orientation

open Binary
variable {v : Nat}

def candidates (A : List (Arc v)) (p : Arc v) : List (Fin v) :=
  (List.finRange v).filter fun z => decide ((p.1,z)∈A ∧ (z,p.2)∈A)

theorem mem_candidates {A : List (Arc v)} {p : Arc v} {z : Fin v} :
    z∈candidates A p ↔ (p.1,z)∈A ∧ (z,p.2)∈A := by
  simp [candidates]

structure Input (A T : List (Arc v)) (H F S : Nat) : Prop where
  noLoops : ∀ e∈A, e.1≠e.2
  taskEnds : ∀ p∈T, p.1≠p.2
  charge : ∀ x, out T x+entering T x ≤ H
  sat : T.length < F*(S+1)
  supply : ∀ p∈T, 2*H+4*F+S < (candidates A p).length

structure Partial (A : List (Arc v)) (F : Nat) (R : List (Step v)) : Prop where
  used : retired R ⊆ A
  unique : (retired R).Nodup
  mids : ∀ z, load R Step.mid z ≤ F

def Available (A : List (Arc v)) (F : Nat) (R : List (Step v)) (p : Arc v) (z : Fin v) : Prop :=
  z∈candidates A p ∧ (p.1,z)∉retired R ∧ (z,p.2)∉retired R ∧ load R Step.mid z<F

theorem Partial.cons {A : List (Arc v)} {F : Nat} {R : List (Step v)} {p : Arc v} {z : Fin v}
    (h : Partial A F R) (loops : ∀ e∈A, e.1≠e.2) (ok : Available A F R p z) :
    Partial A F (⟨p,z⟩::R) := by
  have m := mem_candidates.mp ok.1
  have e : (p.1,z)≠(z,p.2) := fun eq => loops _ m.1 (congrArg Prod.fst eq)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [retired_cons] at ha
    change a∈(p.1,z)::(z,p.2)::retired R at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact m.1
    rcases List.mem_cons.mp ha with rfl | ha
    · exact m.2
    · exact h.used ha
  · rw [retired_cons]
    change ((p.1,z)::(z,p.2)::retired R).Nodup
    exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim e ok.2.1,
      List.nodup_cons.mpr ⟨ok.2.2.1,h.unique⟩⟩
  · intro y
    rw [load_cons]
    change (if z=y then 1 else 0)+load R Step.mid y ≤ F
    by_cases he : z=y
    · subst y
      rw [ite_eq_left (@rfl _ z)]
      have lt := ok.2.2.2
      omega
    · simpa [he] using h.mids y

theorem select_intermediate {A T : List (Arc v)} {H F S : Nat} (I : Input A T H F S)
    (R : List (Step v)) (h : Partial A F R) (sub : (R.map Step.task).Sublist T)
    {p : Arc v} (hp : p∈T) : ∃ z, Available A F R p z := by
  let C := candidates A p
  let f : Fin v → Bool := fun z => decide ((p.1,z)∈retired R)
  let g : Fin v → Bool := fun z => decide ((z,p.2)∈retired R)
  let s : Fin v → Bool := fun z => decide (F ≤ load R Step.mid z)
  have nd : C.Nodup := (List.nodup_finRange v).filter _
  have many : C.length > 2*H+4*F+S := I.supply p hp
  have budget x : incident (retired R) x ≤ H+2*F := by
    have h₁ : out (R.map Step.task) x ≤ out T x :=
      (sub.filter _).length_le
    have h₂ : entering (R.map Step.task) x ≤ entering T x :=
      (sub.filter _).length_le
    have h₃ := I.charge x
    have h₄ := h.mids x
    rw [← both_load_eq_incident _ _ (fun e he => I.noLoops e (h.used he))]
    obtain ⟨h₅,h₆⟩ := loads_retired R x
    omega
  have firstBound : count C f ≤ H+2*F := by
    apply Nat.le_trans _ (budget p.1)
    apply injective_image_le (C.filter f) ((retired R).filter (attached p.1))
      (fun z => (p.1,z)) (nd.filter _)
    · intro a b _ _ e
      exact congrArg Prod.snd e
    · intro z hz
      exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hz).2,by simp [attached]⟩
  have secondBound : count C g ≤ H+2*F := by
    apply Nat.le_trans _ (budget p.2)
    apply injective_image_le (C.filter g) ((retired R).filter (attached p.2))
      (fun z => (z,p.2)) (nd.filter _)
    · intro a b _ _ e
      exact congrArg Prod.fst e
    · intro z hz
      exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hz).2,by simp [attached]⟩
  have lengthBound : R.length ≤ T.length := by simpa using sub.length_le
  have heavy : count C s ≤ S :=
    heavy_load_count R Step.mid C nd F S (Nat.lt_of_le_of_lt lengthBound I.sat)
  have bound : count C (fun z => f z || (g z || s z)) < C.length := by
    have x₁ := count_or_le C f (fun z => g z || s z)
    have x₂ := count_or_le C g s
    omega
  obtain ⟨z,hz,hno⟩ := uncounted_exists C _ bound
  simp only [Bool.or_eq_false_iff,f,g,s,decide_eq_false_iff_not] at hno
  exact ⟨z,hz,hno.1,hno.2.1,Nat.lt_of_not_ge hno.2.2⟩

/-- The two-edge paths use no physical edge twice and have bounded use of intermediates. -/
theorem find_plan {A T : List (Arc v)} {H F S : Nat} (I : Input A T H F S)
    (L : List (Arc v)) (sub : L.Sublist T) :
    ∃ R, Partial A F R ∧ R.map Step.task = L := by
  induction L with
  | nil =>
    refine ⟨[],⟨?_,by simp [retired],?_⟩,rfl⟩
    · intro e he
      simp [retired] at he
    · intro z
      exact Nat.zero_le _
  | cons p L ih =>
    have small : L.Sublist T := (List.sublist_cons_self p L).trans sub
    obtain ⟨R,h,e⟩ := ih small
    have hp : p∈T := sub.subset (List.mem_cons_self ..)
    obtain ⟨z,ok⟩ := select_intermediate I R h (e.symm ▸ small) hp
    exact ⟨⟨p,z⟩::R,h.cons I.noLoops ok,by simp [e]⟩

end BHPT.Orientation
