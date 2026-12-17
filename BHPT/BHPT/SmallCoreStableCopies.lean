module
public import BHPT.SmallCoreKernelColor

@[expose] public section

/-! Deferred acceptance with independently identified bipartite edge
copies, including parallel proposals. One trial always consumes that
copy and can never hide a rejected edge. -/
namespace BHPT.SmallCore.StableCopies

variable {α X Y : Type}

structure Sides (α X Y : Type) where
  left : α→X
  right : α→Y
  rank : α→Nat

def Arc (B : Sides α X Y) (a b : α) : Prop :=
  (B.left a=B.left b ∧ B.rank a<B.rank b) ∨
    (B.right a=B.right b ∧ B.rank b<B.rank a)

structure State (B : Sides α X Y) (all pending held : List α) : Prop where
  pendingND : pending.Nodup
  heldND : held.Nodup
  pendingSub : pending⊆all
  heldSub : held⊆all
  separated : ∀ a∈pending, a∉held
  leftMatch : ∀ a∈held, ∀ b∈held, B.left a=B.left b → a=b
  rightMatch : ∀ a∈held, ∀ b∈held, B.right a=B.right b → a=b
  leftBest : ∀ a∈pending, ∀ b∈held, B.left a=B.left b → B.rank a≤B.rank b
  rejected : ∀ a∈all, a∉pending → a∉held →
    ∃ b∈held, B.right a=B.right b ∧ B.rank b≤B.rank a

theorem start (B : Sides α X Y) (all : List α) (nd : all.Nodup) : State B all all [] :=
  ⟨nd,by simp,fun _ h => h,by simp,by simp,by simp,by simp,by simp,
    fun a ha no _ => False.elim (no ha)⟩

private theorem maximum (A : List α) (w : α→Nat) (nonempty : A≠[]) :
    ∃ a∈A, ∀ b∈A, w b≤w a := by
  induction A with
  | nil => exact False.elim (nonempty rfl)
  | cons a A ih =>
    by_cases h : A=[]
    · subst A
      exact ⟨a,List.mem_cons_self,fun b hy => by
        rw [List.mem_singleton.mp hy]
        exact Nat.le_refl _⟩
    obtain ⟨p,hp,best⟩ := ih h
    by_cases greater : w a≤w p
    · refine ⟨p,List.mem_cons_of_mem _ hp,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact greater
      · exact best b hb
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_trans (best b hb) (by omega)

private theorem best_for_left (B : Sides α X Y) (P : List α) {e : α} (he : e∈P) :
    ∃ p∈P, B.left p=B.left e ∧
      ∀ a∈P, B.left a=B.left p → B.rank a≤B.rank p := by
  classical
  let options := P.filter (fun a => decide (B.left a=B.left e))
  have inOptions : e∈options := List.mem_filter.mpr ⟨he,decide_eq_true rfl⟩
  have ne : options≠[] := by intro h; rw [h] at inOptions; exact List.not_mem_nil inOptions
  obtain ⟨p,hp,best⟩ := maximum options B.rank ne
  obtain ⟨inP,side⟩ := List.mem_filter.mp hp
  have eq : B.left p=B.left e := of_decide_eq_true side
  exact ⟨p,inP,eq,fun a ha h =>
    best a (List.mem_filter.mpr ⟨ha,decide_eq_true (h.trans eq)⟩)⟩

noncomputable def survivors (B : Sides α X Y) (M : List α) (e : α) : List α := by
  classical
  exact M.filter (fun m => decide (B.right m≠B.right e))

theorem mem_survivors {B : Sides α X Y} {M : List α} {e m : α} :
    m∈survivors B M e ↔ m∈M ∧ B.right m≠B.right e := by
  classical
  simp [survivors]

variable [DecidableEq α]

/-- A successful proposal replaces at most the unique matched copy on
its right shore. Every earlier rejection still has a dominating held
copy after this replacement, including at a parallel incidence. -/
theorem accept {B : Sides α X Y} {A P M : List α} (st : State B A P M) (e : α)
    (propose : e∈P) (freeLeft : ∀ a∈M,B.left a≠B.left e)
    (best : ∀ a∈P,B.left a=B.left e → B.rank a≤B.rank e)
    (accepts : ∀ a∈M,B.right a=B.right e → B.rank e≤B.rank a) :
    State B A (P.erase e) (e::survivors B M e) := by
  let S := survivors B M e
  have sub : S⊆M := fun _ h => (mem_survivors.mp h).1
  have lifted (a : α) (ha : a∈M) :
      ∃ b∈e::S, B.right a=B.right b ∧ B.rank b≤B.rank a := by
    by_cases same : B.right a=B.right e
    · exact ⟨e,List.mem_cons_self,same,accepts a ha same⟩
    · exact ⟨a,List.mem_cons_of_mem _ (mem_survivors.mpr ⟨ha,same⟩),rfl,Nat.le_refl _⟩
  have eNo : e∉S := fun h => (mem_survivors.mp h).2 rfl
  have sn : S.Nodup := st.heldND.filter _
  refine ⟨st.pendingND.erase e,List.nodup_cons.mpr ⟨eNo,sn⟩,
    fun _ h => st.pendingSub (List.mem_of_mem_erase h),?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact st.pendingSub propose
    · exact st.heldSub (sub hb)
  · intro a ha h
    rcases List.mem_cons.mp h with eq | old
    · subst a
      exact st.pendingND.not_mem_erase ha
    · exact st.separated a (List.mem_of_mem_erase ha) (sub old)
  · intro a ha b hb eq
    rcases List.mem_cons.mp ha with ae | ae
    · subst a
      rcases List.mem_cons.mp hb with be | be
      · exact be.symm
      · exact False.elim (freeLeft b (sub be) eq.symm)
    · rcases List.mem_cons.mp hb with be | be
      · subst b
        exact False.elim (freeLeft a (sub ae) eq)
      · exact st.leftMatch a (sub ae) b (sub be) eq
  · intro a ha b hb eq
    rcases List.mem_cons.mp ha with ae | ae
    · subst a
      rcases List.mem_cons.mp hb with be | be
      · exact be.symm
      · exact False.elim ((mem_survivors.mp be).2 eq.symm)
    · rcases List.mem_cons.mp hb with be | be
      · subst b
        exact False.elim ((mem_survivors.mp ae).2 eq)
      · exact st.rightMatch a (sub ae) b (sub be) eq
  · intro a ha b hb same
    rcases List.mem_cons.mp hb with be | be
    · subst b
      exact best a (List.mem_of_mem_erase ha) same
    · exact st.leftBest a (List.mem_of_mem_erase ha) b (sub be) same
  · intro a ha notP notM
    have neq : a≠e := fun h => notM (List.mem_cons.mpr (.inl h))
    have no : a∉P := fun h => notP ((List.mem_erase_of_ne neq).mpr h)
    by_cases before : a∈M
    · exact lifted a before
    · obtain ⟨b,hb,same,cost⟩ := st.rejected a ha no before
      obtain ⟨c,hc,same',cost'⟩ := lifted b hb
      exact ⟨c,hc,same.trans same',Nat.le_trans cost' cost⟩

/-- An unsuccessful proposal also disappears from the unused-copy list,
and its own blocking right mate is kept in the rejection ledger. -/
theorem reject {B : Sides α X Y} {A P M : List α} (st : State B A P M) (e : α)
    (block : ∃ a∈M,B.right e=B.right a ∧ B.rank a≤B.rank e) :
    State B A (P.erase e) M := by
  refine ⟨st.pendingND.erase e,st.heldND,fun _ h => st.pendingSub (List.mem_of_mem_erase h),
    st.heldSub,fun a h => st.separated a (List.mem_of_mem_erase h),
    st.leftMatch,st.rightMatch,fun a h => st.leftBest a (List.mem_of_mem_erase h),?_⟩
  intro a ha notP notM
  by_cases eq : a=e
  · subst a
    exact block
  · exact st.rejected a ha (fun h => notP ((List.mem_erase_of_ne eq).mpr h)) notM

/-- Run deferred acceptance until there are no more unused proposals
at an unmatched left vertex. -/
theorem terminate (B : Sides α X Y) (A P M : List α) (st : State B A P M) :
    ∃ U K, State B A U K ∧
      ∀ e∈U, ∃ g∈K, B.left e=B.left g := by
  classical
  have step (fuel : Nat) :
      ∀ P M, P.length≤fuel → State B A P M →
        ∃ U K, State B A U K ∧ ∀ e∈U, ∃ g∈K, B.left e=B.left g := by
    induction fuel with
    | zero =>
      intro P M cap state
      have nil : P=[] := List.length_eq_zero_iff.mp (by omega)
      subst P
      exact ⟨[],M,state,by simp⟩
    | succ n ih =>
      intro P M cap state
      by_cases has : ∃ e∈P, ∀ a∈M,B.left a≠B.left e
      · obtain ⟨e,he,free⟩ := has
        obtain ⟨p,hp,same,best⟩ := best_for_left B P he
        have freeP : ∀ a∈M,B.left a≠B.left p := by
          intro a ha bad
          exact free a ha (bad.trans same)
        have small : (P.erase p).length≤n := by
          rw [List.length_erase_of_mem hp]
          omega
        by_cases ok : ∀ a∈M,B.right a=B.right p → B.rank p≤B.rank a
        · exact ih _ _ small (accept state p hp freeP best ok)
        · have block : ∃ a∈M,B.right p=B.right a ∧ B.rank a≤B.rank p := by
            apply Classical.byContradiction
            intro no
            apply ok
            intro a ha eq
            exact Nat.le_of_not_gt (fun h => no ⟨a,ha,eq.symm,Nat.le_of_lt h⟩)
          exact ih _ _ small (reject state p block)
      · refine ⟨P,M,state,?_⟩
        intro e he
        apply Classical.byContradiction
        intro no
        exact has ⟨e,he,fun a ha eq => no ⟨a,ha,eq.symm⟩⟩
  exact step P.length P M (Nat.le_refl _) st

/-- Opposing strict preferences induced by a proper ordinary edge
ranking give a kernel on every selected list of physical edge copies. -/
theorem kernel_of_rank (B : Sides α X Y) (A : List α) (nd : A.Nodup)
    (properL : ∀ a∈A, ∀ b∈A, B.left a=B.left b → B.rank a=B.rank b → a=b)
    (properR : ∀ a∈A, ∀ b∈A, B.right a=B.right b → B.rank a=B.rank b → a=b) :
    ∃ K, KernelColor.Kernel (Arc B) A K := by
  obtain ⟨U,K,st,done⟩ := terminate B A A [] (start B A nd)
  refine ⟨K,st.heldND,st.heldSub,?_,?_⟩
  · intro a ha b hb edge
    rcases edge with ⟨same,lt⟩ | ⟨same,lt⟩
    · have eq := st.leftMatch a ha b hb same
      rw [eq] at lt
      omega
    · have eq := st.rightMatch a ha b hb same
      rw [eq] at lt
      omega
  · intro a ha not
    classical
    by_cases e : a∈U
    · obtain ⟨b,hb,same⟩ := done a e
      have le := st.leftBest a e b hb same
      have ne : B.rank a≠B.rank b := fun h => not ((properL a ha b (st.heldSub hb) same h).symm ▸ hb)
      exact ⟨b,hb,.inl ⟨same,by omega⟩⟩
    · obtain ⟨b,hb,same,le⟩ := st.rejected a ha e not
      have ne : B.rank a≠B.rank b := fun h => not ((properR a ha b (st.heldSub hb) same h).symm ▸ hb)
      exact ⟨b,hb,.inr ⟨same,by omega⟩⟩

end BHPT.SmallCore.StableCopies
