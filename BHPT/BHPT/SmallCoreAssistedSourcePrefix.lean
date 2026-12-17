module
public import BHPT.SmallCoreAssistedRooted

@[expose] public section

namespace BHPT.SmallCore.Assisted

private theorem mass_append_nat (L M : List α) (w : α→Nat) :
    mass (L++M) w=mass L w+mass M w := by unfold mass; rw [List.map_append,List.sum_append]

private theorem mass_perm_nat {L M : List α} (eq : L.Perm M) (w : α→Nat) :
    mass L w=mass M w := by
  induction eq with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun n => w a+n) ih
  | swap => change _+(_+_) = _+(_+_); omega
  | trans _ _ h k => exact h.trans k

theorem crossing_prefix (L : List α) (w : α→Nat) (goal step : Nat)
    (plenty : goal≤mass L w) (upper : ∀ u∈L,w u≤step) :
    ∃ A B, L=A++B ∧ goal≤mass A w ∧ mass A w≤goal+step := by
  induction L generalizing goal with
  | nil => exact ⟨[],[],rfl,plenty,Nat.zero_le _⟩
  | cons u L ih =>
    by_cases h : goal≤w u
    · exact ⟨[u],L,rfl,by simpa [mass] using h,by
        have z := upper u List.mem_cons_self
        simp [mass]
        omega⟩
    · have gt : w u<goal := Nat.lt_of_not_ge h
      have next : goal-w u≤mass L w := by
        change goal≤w u+mass L w at plenty
        omega
      obtain ⟨A,B,cut,lo,hi⟩ := ih (goal-w u) next (fun x xm => upper x (List.mem_cons_of_mem _ xm))
      refine ⟨u::A,B,congrArg (List.cons u) cut,?_,?_⟩
      · change _≤w u+mass A w
        omega
      · change w u+mass A w≤_
        omega

def effective (q : Nat) (w : Nat) := min w (q/1000)

theorem effective_pos {q K w : Nat} (q0 : 2000≤q) (K0 : 2≤K) (big : K≤w) :
    2≤effective q w := by
  unfold effective
  omega

theorem effective_ratio {q w : Nat} (q0 : 2000≤q) (sm : w≤q) :
    w≤2000*effective q w := by unfold effective; omega

def byCapacity (q : Nat) (w : α→Nat) (L : List α) : List α :=
  L.mergeSort (fun x y => decide (effective q (w y)≤effective q (w x)))

theorem cap_ordered (q : Nat) (w : α→Nat) (L : List α) :
    (byCapacity q w L).Pairwise (fun x y => effective q (w y)≤effective q (w x)) := by
  let comp := fun x y => decide (effective q (w y)≤effective q (w x))
  have ha := List.pairwise_mergeSort (le:=comp)
    (fun _ _ _ e f => decide_eq_true (Nat.le_trans (of_decide_eq_true f) (of_decide_eq_true e)))
    (fun x y => by
      show (decide (effective q (w y)≤effective q (w x)) ||
        decide (effective q (w x)≤effective q (w y))) = true
      rcases Nat.le_total (effective q (w y)) (effective q (w x)) with k|k <;> simp [k]) L
  exact ha.imp (fun h => of_decide_eq_true h)

/-- Select the guard pair and the original parent-first center prefix
from a chosen independent eligible roster; no preselected centers or
effective stock assumptions. Quantities are paper constants, and the
outgoing slot cap is the exact integral min. -/
theorem source_center_prefix (T : Tree) (root : Fin T.order)
    (L : List (Fin T.order)) (w : Fin T.order→Nat) (q K : Nat)
    (Q0 : 2000≤q) (K0 : 2≤K) (nd : L.Nodup)
    (scope : ∀ u∈L,K≤w u ∧ w u≤q)
    (total : 2000002*q≤mass L w) :
    ∃ g₀ g₁ A B D,
      (g₀::g₁::D).Perm L ∧ orderedForest T root D=A++B ∧
      (g₀::g₁::A).Nodup ∧
      (∀ u∈A,effective q (w u)≤effective q (w g₁)) ∧
      2≤effective q (w g₁) ∧ effective q (w g₁)≤effective q (w g₀) ∧
      1000*q≤mass A (fun u => effective q (w u)) ∧
      mass (g₀::g₁::A) w≤3000000*q ∧
      K*(g₀::g₁::A).length≤3000000*q := by
  let sorted := byCapacity q w L
  have perm : sorted.Perm L := List.mergeSort_perm _ _
  have nds := perm.nodup_iff.mpr nd
  have order := cap_ordered q w L
  have sm (u : Fin T.order) (um : u∈sorted) : K≤w u ∧ w u≤q :=
    scope u (perm.mem_iff.mp um)
  have whole : 2000002*q≤mass sorted w := by rwa [mass_perm_nat perm] 
  cases h : sorted with
  | nil =>
    rw [h] at whole
    exact False.elim (by change 2000002*q≤0 at whole; omega)
  | cons g₀ r =>
    cases r with
    | nil =>
      have a := (sm g₀ (h ▸ List.mem_cons_self)).2
      rw [h] at whole
      exact False.elim (by simpa [mass] using (show ¬2000002*q≤w g₀ by omega) whole)
    | cons g₁ D =>
      have first := sm g₀ (h ▸ List.mem_cons_self)
      have second := sm g₁ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      let X := orderedForest T root D
      let f := fun u => effective q (w u)
      have raw : 2000000*q≤mass D w := by
        rw [h] at whole
        change 2000002*q≤w g₀+(w g₁+mass D w) at whole
        omega
      have pass (u : Fin T.order) (um : u∈D) : K≤w u ∧ w u≤q :=
        sm u (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ um))
      have den : 1000*q≤mass X f := by
        have p : mass D w≤mass D (fun u => 2000*f u) := DegreeLedger.sum_map_le D _ _
          (fun u um => effective_ratio Q0 (pass u um).2)
        rw [mass_scale] at p
        have ep := mass_perm_nat (orderedForest_perm T root D) f
        change mass X f=mass D f at ep
        omega
      obtain ⟨A,B,split,lo,hi⟩ := crossing_prefix X f (1000*q) (q/1000) den
        (fun _ _ => Nat.min_le_right _ _)
      have nD := (List.nodup_cons.mp (List.nodup_cons.mp (h ▸ nds)).2).2
      have aD : A⊆D := by
        intro u um
        have inX : u∈X := split.symm ▸ List.mem_append_left B um
        exact (orderedForest_perm T root D).mem_iff.mp inX
      have full : (g₀::g₁::A).Nodup := by
        have xx : X.Nodup := (orderedForest_perm T root D).nodup_iff.mpr nD
        have an := (List.nodup_append.mp (split ▸ xx)).1
        have dd := List.nodup_cons.mp (h ▸ nds)
        have ee := List.nodup_cons.mp dd.2
        refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun z => ee.1 (aD z),an⟩⟩
        exact fun hm => dd.1 (List.mem_cons.mpr ((List.mem_cons.mp hm).elim Or.inl (fun a => .inr (aD a))))
      have order' : sorted.Pairwise (fun u v => effective q (w v)≤effective q (w u)) := order
      have ord := h ▸ order'
      have bound (u : Fin T.order) (um : u∈A) : f u≤f g₁ :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 u (aD um)
      have top : f g₁≤f g₀ := (List.pairwise_cons.mp ord).1 g₁ List.mem_cons_self
      have ra : mass A w≤2000*mass A f := by
        have proof : mass A w≤mass A (fun u => 2000*f u) :=
          DegreeLedger.sum_map_le A _ _ (fun u um => effective_ratio Q0 (pass u (aD um)).2)
        rwa [mass_scale] at proof
      have final : mass (g₀::g₁::A) w≤3000000*q := by
        change w g₀+(w g₁+mass A w)≤_
        omega
      have many : mass (g₀::g₁::A) (fun _ => K)≤mass (g₀::g₁::A) w :=
        DegreeLedger.sum_map_le _ _ _ (fun u um =>
          (List.mem_cons.mp um).elim (fun e => e.symm ▸ first.1)
            (fun h' => (List.mem_cons.mp h').elim (fun e => e.symm ▸ second.1) (fun m => (pass u (aD m)).1)))
      rw [mass_const] at many
      exact ⟨g₀,g₁,A,B,D,h ▸ perm,split,full,bound,effective_pos Q0 K0 second.1,top,lo,final,
        Nat.le_trans many final⟩

end BHPT.SmallCore.Assisted
