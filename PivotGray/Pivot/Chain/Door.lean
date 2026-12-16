module
public import Pivot.Chain.ArcMark

/-! # The common mark on the closing row

After fixing the first exit, the two projected rows agree: a step
to the sink and a step to the first position have the same effect.
Delete the selected last exit, list the remaining line, and attach
the deleted layer at the all-left end.
-/
@[expose] public section
namespace Pivot
open Line

theorem Line.fixedFirst {n : Nat} (G : Line n) {l r : State n}
    (hn : 0 < n) (h : ∀ j, j < n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) :
    Hamilton (frozen G ⟨0,hn⟩ (l ⟨0,hn⟩)) Flip l (firstBreak l r) := by
  cases n with
  | zero => omega
  | succ n =>
    have ex : Exit G 0 (l 0) := ⟨(hl _).1,(hl _).2⟩
    have p := frozenFirst G hl hr ne (h n (by omega)) ex
    have endEq : addFirst (l 0) (r ∘ Fin.succ) = firstBreak l r := by
      funext j
      cases j using Fin.cases with
      | zero => exact addFirst_zero _ _
      | succ j => simp [firstBreak]
    rw [addFirst_eta,endEq] at p
    exact p

namespace Wall
noncomputable section
variable {k m : Nat} (W : Wall k m)

theorem firstN : Exit W.N 0 (W.L 0) := ⟨(W.innerL W.B _).1,(W.innerL W.B _).2⟩
theorem firstM : Exit W.M 0 (W.L 0) := ⟨(W.innerL W.A _).1,(W.innerL W.A _).2⟩

theorem afterFirst {x} (hx : W.After x) : x 0 = W.L 0 := by
  obtain ⟨i,p⟩ := departure hx.2
  have ex := departure_exit W.N (W.innerR W.B) W.noJumpN W.forwardN hx.1 p
  have real := final_exit (k := k+1) (m := m+1) W.G W.P.forward W.P.closing ex
  by_cases z : i = 0
  · subst i
    exact W.simple _ _ _ real.1 W.L_exit.1 (real.2.trans W.L_exit.2.symm)
  have nz : i.val ≠ 0 := fun e => z (Fin.ext e)
  have ei : i = Fin.last k := Fin.ext (W.sole (W.D.lo i) _
    ⟨by simp [D]; omega,by simp [D]; omega,real⟩)
  subst i
  have eq : x (Fin.last k) = W.e :=
    W.simple _ _ _ real.1 W.internal.1 (real.2.trans W.internal.2.symm)
  exact False.elim (p.2 (eq.trans W.R_last.symm))

theorem commonTail :
    W.M.exterior (removeFirst k) = W.N.exterior (removeFirst k) := by
  have eq : ∀ i a, (W.M.exterior (removeFirst k)).head i a =
      (W.N.exterior (removeFirst k)).head i a := by
    intro i a
    change (removeFirst k).outside (W.M.head i.succ a) =
      (removeFirst k).outside (W.N.head i.succ a)
    cases e : W.G.head (W.D.lo i.succ) a with
    | none => rw [W.project_none W.A e,W.project_none W.B e]
    | some z =>
      rcases W.D.onto z with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · rw [W.project_lo W.A e,W.project_lo W.B e]
      · rw [(W.project_hi e).1,(W.project_hi e).2]
        exact ((removeFirst k).outside_lo 0).symm
  exact congrArg (Net.mk (W.M.exterior (removeFirst k)).labels) (funext fun i => funext (eq i))

theorem after_iff (x) : W.After x ↔ W.M.Valid x ∧ x 0 = W.L 0 := by
  have valid : x 0 = W.L 0 → (W.M.Valid x ↔ W.N.Valid x) := by
    intro h
    have eq : addFirst (W.L 0) (x ∘ Fin.succ) = x := by rw [← h,addFirst_eta]
    conv => lhs; rw [← eq,first_valid W.M W.firstM]
    conv => rhs; rw [← eq,first_valid W.N W.firstN]
    rw [W.commonTail]
  constructor
  · intro hx
    have f := W.afterFirst hx
    exact ⟨(valid f).mpr hx.1,f⟩
  · rintro ⟨hx,f⟩
    exact ⟨(valid f).mp hx,fun e => W.ineq 0 (f.symm.trans (congrFun e 0))⟩

abbrev Removed (a : Nat) (x : State (k+1)) := W.After x ∧ x (Fin.last k) = a
abbrev Kept (a : Nat) (x : State (k+1)) := W.After x ∧ x (Fin.last k) ≠ a

theorem removed {a} (ha : a = W.e ∨ a = W.f) :
    Hamilton (W.Removed a) Flip (W.topAt a) (W.rowAt a) := by
  have path := (fixedFirst W.slope W.kpos (fun j hj => W.h j (by omega))
    W.downLeft W.downRight W.downDiff).rev Flip.symm
  apply path.map (fun z => addLast z a)
    (fun _ _ _ _ e => (addLast_inj e).1) (fun _ _ _ _ edge => addLast_flip (.inl ⟨edge,rfl⟩))
  intro x
  constructor
  · rintro ⟨hx,e⟩
    have z := (W.after_iff _).mp hx
    have p := addLast_eta x
    rw [e] at p
    have m : a ∈ W.Opt (x ∘ Fin.castAdd 1) := by
      rw [Opt,mem_options,p]; exact z.1
    exact ⟨_,⟨(W.option_iff ha).mp m,z.2⟩,p⟩
  · rintro ⟨z,⟨hz,f⟩,rfl⟩
    exact ⟨(W.after_iff _).mpr ⟨(mem_options _).mp ((W.option_iff ha).mpr hz),
      (addLast_low z a W.front).trans f⟩,addLast_high _ _⟩

theorem kept {a b : Nat} (ha : a = W.e ∨ a = W.f) (hb : b = W.e ∨ b = W.f)
    (ne : a ≠ b) : Hamilton (W.Kept a) Flip W.L (W.topAt b) := by
  let F := Line.exclude W.M (Fin.last k) a
  let r := addLast W.u b
  have off : W.d ≠ a := ha.elim (fun e => e.symm ▸ Ne.symm W.el) (fun e => e.symm ▸ Ne.symm W.fd)
  have lf : Left F W.L := by
    intro j
    exact ⟨(exclude_mem _ _ _ _ _).mpr
      ⟨(W.innerL W.A _).1,by intro e; subst j; exact off⟩,(W.innerL W.A _).2⟩
  have rm : Right W.M r := by
    rcases hb with rfl | rfl
    · rw [show r = W.R from W.right_as_last.symm]
      exact W.innerR W.A
    · rw [show r = W.C from W.C_as_last.symm]; exact W.innerA
  have rf : Right F r := by
    intro j
    refine ⟨(exclude_mem _ _ _ _ _).mpr ⟨(rm _).1,?_⟩,(rm _).2⟩
    intro e
    subst j; rw [show r (Fin.last k) = b from addLast_high _ _]
    exact Ne.symm ne
  have df : ∀ j, W.L j ≠ r j := by
    intro j eq
    have left := (lf j).2
    rw [eq,(rf _).2] at left
    exact left_right_ne (Nat.succ_lt_succ W.kpos) left.symm
  have path := fixedFirst F (Nat.zero_lt_succ k) (fun j hj => W.h _ (by omega)) lf rf df
  have endEq : firstBreak W.L r = W.topAt b := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      rw [topAt,addLast_low,firstBreak,show r (i.castAdd 1) = W.u i from addLast_low _ _ i]
      rfl
    | right i =>
      have e : i = 0 := by omega
      subst i
      change firstBreak _ _ (Fin.last k) = W.topAt b (Fin.last k)
      rw [firstBreak,ite_eq_right (by simp [Nat.ne_of_gt W.kpos]),topAt,addLast_high]
      exact addLast_high _ _
  rw [endEq] at path
  apply path.congr
  intro z
  change F.Valid z ∧ z 0 = W.L 0 ↔ W.After z ∧ z (Fin.last k) ≠ a
  unfold F
  rw [exclude_valid,W.after_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem door {a : Nat} (ha : a = W.f ∨ a = W.e) :
    Tagged W.After Flip W.center W.E (W.rowAt a) W.L := by
  have path : ∀ b, (b = W.e ∨ b = W.f) → a ≠ b →
      Marked W.After Flip (W.topAt a) (W.topAt b) (W.rowAt a) W.L := by
    intro b hb ne
    have step : Flip (W.rowAt a) W.L := by
      have nd : a ≠ W.d := ha.elim (fun e => e.symm ▸ W.fd) (fun e => e.symm ▸ W.el)
      have edge : Flip (W.rowAt a) (addLast W.l W.d) := addLast_flip (.inr ⟨rfl,nd⟩)
      rw [W.left_as_last] at edge; exact edge
    refine ((W.removed ha.symm).markJoin (W.kept ha.symm hb ne)
      (fun z r k => k.2 r.2) step).congr ?_
    intro z
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (Classical.em (z (Fin.last k) = a)).elim (fun e => .inl ⟨h,e⟩) (fun e => .inr ⟨h,e⟩)⟩
  rw [W.E_as_last]
  rcases ha with rfl | rfl
  · exact .inr ((path W.e (.inl rfl) (Ne.symm W.ef)).reverse Flip.symm)
  · exact .inl (path W.f (.inr rfl) W.ef)

theorem boundary (jump : HasJump W.G) : Hamilton W.G.Valid Flip W.P.l W.P.E := by
  obtain ⟨_,a,p⟩ := W.beforePath jump
  exact W.finishAt p (W.door a)

end
end Wall
end Pivot
