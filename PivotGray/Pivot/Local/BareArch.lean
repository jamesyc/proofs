module
public import Pivot.Local.Interior
public import Pivot.Local.Partition

/-!
# The interior without crossings

When there is no internal crossing, the only blue exit of the
interior is the distinguished final step. Consequently the optional
first label occurs over just the rightmost interior state.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {z : State n} {a : Nat}

theorem middleUnchanged (bare : ¬ P.InternalCross) (i : Fin n)
    (mem : a ∈ P.mids.labels i) (t : State m) :
    (P.net P.X).head (P.middle i) a = (P.net t).head (P.middle i) a := by
  apply Classical.byContradiction
  exact fun ne => bare ⟨P.middle i,by simp [middle],by simp [middle],a,
    P.changedCross mem ne⟩

theorem onlyBlue (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (i : Fin n) (mem : a ∈ P.mids.labels i) (blue : P.dye i a) :
    a = P.innerR i := by
  change (terminal (n+1)).outside ((P.net P.X).head (P.middle i) a) = none at blue
  have e : (P.net P.X).head (P.middle i) a = some (Fin.last (n+1)) := by
    cases he : (P.net P.X).head (P.middle i) a with
    | none =>
      exact (P.noInternal c.simple P.validX ⟨P.middle i,by simp [middle],
        by simp [middle],a,mem,he⟩).elim
    | some t =>
      rw [he] at blue
      rcases (terminal (n+1)).onto t with ⟨b,rfl⟩ | ⟨j,rfl⟩
      · have eb : b = 0 := by omega
        subst b; rfl
      · rw [Split.outside_hi] at blue
        contradiction
  rcases P.projectedHead e with h|⟨j,h,_⟩
  · have no : ¬ (P.middle i).val + 1 < (Fin.last (n+1)).val := fun lt => P.noJumpInside c.simple (P.middle i) (Fin.last (n+1)) lt a mem h
    have le : (P.middle i).val + 1 = n+1 := by
      simp only [Fin.val_last,midIndex] at no ⊢
      omega
    let t := P.D.lo (P.middle i)
    have tb : t.val+1<n+2+m := by simp [t,D,middle];omega
    have eq : P.innerR i = P.c t := by
      change P.R (P.middle i) = P.c t
      unfold R turn
      rw [ite_eq_right (by omega)]
      rfl
    rw [eq]
    apply P.noAlias c.slim (i := t) (by simp [t,D,middle,root,Fin.ext_iff]) mem (P.c_mem _)
    refine h.trans ?_
    rw [(P.forward _ tb).2]
    unfold rightHead
    rw [dite_eq_left tb]
    exact congrArg some (Fin.ext le.symm)
  · exact (bare ⟨P.middle i,by simp [middle],by simp [middle],a,mem,j,h⟩).elim

theorem singletonArch (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (hz : P.Arch z) : z = P.innerR := by
  rcases hz with e|⟨i,_,_,ex,ne,blue⟩
  · exact e
  · exact (ne (P.onlyBlue c bare i ex.1 blue)).elim

theorem innerValidRight : P.mids.Valid P.innerR := by
  let G : Chain n := ⟨P.mids.labels,P.mids.head,P.innerL,P.innerR,
    fun i => (P.inner_left i).1,fun i => (P.inner_right i).1,
    P.inner_diff,fun i => (P.inner_left i).2,fun i => (P.inner_right i).2⟩
  exact G.valid_right

theorem packBare (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (ha : P.eligible a) :
    P.Down P.X (P.pack z a) ↔ P.mids.Valid z ∧ (a = P.R 0 → z = P.innerR) := by
  by_cases r : a = P.R 0
  · subst a
    by_cases pos : 0 < n
    · rw [P.packLive c pos]
      constructor
      · intro hz
        have e := P.singletonArch c bare hz
        exact ⟨e.symm ▸ P.innerValidRight,fun _ => e⟩
      · intro h
        exact Or.inl (h.2 rfl)
    · have ez : z = P.innerR := funext fun i => (pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim
      subst z
      refine iff_of_true ?_ ⟨P.innerValidRight,fun _ => rfl⟩
      rw [P.pack_valid]
      have e : addFirst (P.R 0) P.innerR = P.borderR := addFirst_eta P.borderR
      rw [e]
      refine ⟨fun i => (P.board_right i).1,fun i => .exit ?_⟩
      rw [Net.parent,(P.board_right _).2]
      simp [rightHead,show ¬i.val+1<n+1 by omega]
  · rw [P.pack_valid,first_valid _ (P.boardExit c ha r)]
    exact (and_iff_left (fun h => (r h).elim)).symm

end Pivot.ClockFrame
