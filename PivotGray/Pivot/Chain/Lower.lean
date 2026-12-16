module
public import Pivot.Chain.Skirt

/-! # The interval before the internal exit

At the exterior row A all heads beyond the wall project to the sink.
On the lower interval the only extra exits are precisely the jumps
to the first position beyond the wall.
-/
@[expose] public section
namespace Pivot.Wall
open Line
noncomputable section
variable {k m : Nat} (W : Wall k m)

abbrev M := W.net W.A
abbrev N := W.net W.B
abbrev slope := W.M.exterior (Line.terminal k)
abbrev l := W.L ∘ Fin.castAdd 1
abbrev u := W.C ∘ Fin.castAdd 1
abbrev v := firstBreak W.l W.u
abbrev core (i : Fin k) := W.D.lo (i.castAdd 1)
abbrev front : Fin k := ⟨0,W.kpos⟩

theorem M_hi (j : Fin (m+1)) :
    W.D.resolve (W.G.fixed W.D W.A) (some (W.D.hi j)) = none :=
  Split.resolve_eq _ _ (final_trace (k := k+1) (m := m+1) W.G
    (fun i _ => W.trueRight i) (final_sink _ W.trueRight) j)

theorem N_hi (j : Fin (m+1)) :
    W.D.resolve (W.G.fixed W.D W.B) (some (W.D.hi j)) = some 0 :=
  Split.resolve_eq _ _ (final_trace (k := k+1) (m := m+1) W.G
    W.P.forward (final_closing (k := k+1) (m := m+1) W.G W.P.closing (Nat.zero_lt_succ k)) j)

theorem project_none (y) {i : Fin (k+1)} {b}
    (h : W.G.head (W.D.lo i) b = none) : (W.net y).head i b = none := by
  change W.D.resolve _ (W.G.head (W.D.lo i) b) = _
  rw [h,W.D.resolve_none]

theorem project_lo (y) {i j : Fin (k+1)} {b}
    (h : W.G.head (W.D.lo i) b = some (W.D.lo j)) : (W.net y).head i b = some j := by
  change W.D.resolve _ (W.G.head (W.D.lo i) b) = _
  rw [h,W.D.resolve_lo]

theorem project_hi {i : Fin (k+1)} {j : Fin (m+1)} {b}
    (h : W.G.head (W.D.lo i) b = some (W.D.hi j)) :
    W.M.head i b = none ∧ W.N.head i b = some 0 := by
  change W.D.resolve _ (W.G.head (W.D.lo i) b) = none ∧
    W.D.resolve _ (W.G.head (W.D.lo i) b) = some 0
  rw [h]
  exact ⟨W.M_hi j,W.N_hi j⟩

theorem low_head (i j : Fin k) (b) :
    W.slope.head i b = some j ↔ W.G.head (W.core i) b = some (W.core j) := by
  change (Line.terminal k).outside (W.M.head (i.castAdd 1) b) = some j ↔
    W.G.head (W.D.lo (i.castAdd 1)) b = some (W.D.lo (j.castAdd 1))
  cases eq : W.G.head (W.D.lo (i.castAdd 1)) b with
  | none =>
    rw [W.project_none _ eq]
    exact iff_of_false (by intro e; contradiction) (by simp)
  | some z =>
    rcases W.D.onto z with ⟨a,rfl⟩ | ⟨t,rfl⟩
    · rw [W.project_lo _ eq]
      rcases (Line.terminal k).onto a with ⟨c,rfl⟩ | ⟨c,rfl⟩
      · rw [(Line.terminal k).outside_lo]
        have ec : c = 0 := by omega
        subst c
        simp [D,terminal_lo,Fin.ext_iff]; omega
      · rw [(Line.terminal k).outside_hi]
        simp [D,Fin.ext_iff]
    · rw [(W.project_hi eq).1]
      exact iff_of_false (by intro e; contradiction)
        (by simp [D,Fin.ext_iff]; omega)

theorem low_sink (i : Fin k) (b : Nat) (sink : W.slope.head i b = none) :
    W.G.head (W.core i) b = none ∨ W.G.head (W.core i) b = some W.t ∨
    ∃ j, W.G.head (W.core i) b = some (W.D.hi j) := by
  cases eq : W.G.head (W.core i) b with
  | none => exact .inl rfl
  | some z =>
    rcases W.D.onto z with ⟨a,rfl⟩ | ⟨j,rfl⟩
    · rcases (Line.terminal k).onto a with ⟨c,rfl⟩ | ⟨j,rfl⟩
      · have ec : c = 0 := by omega
        subst c; exact .inr (.inl rfl)
      · have bad := (W.low_head i j b).mpr eq
        rw [sink] at bad; contradiction
    · exact .inr (.inr ⟨j,rfl⟩)

theorem downLeft : Left W.slope W.l := by
  intro i
  refine ⟨(W.innerL W.A _).1,?_⟩
  change (Line.terminal k).outside (W.M.head (i.castAdd 1) (W.L (i.castAdd 1))) = _
  rw [(W.innerL W.A _).2,left_lo]
  cases leftHead i with
  | none => rfl
  | some j => exact (Line.terminal k).outside_hi _

theorem downRight : Right W.slope W.u := by
  intro i
  refine ⟨(W.innerA _).1,?_⟩
  change (Line.terminal k).outside (W.M.head (i.castAdd 1) (W.C (i.castAdd 1))) = _
  rw [(W.innerA _).2]
  by_cases h : i.val+1 < k
  · rw [right_lo i h]
    exact ((Line.terminal k).outside_hi _).trans (by simp [rightHead,h])
  · rw [right_lo_last i (by omega) (by decide : 0 < 1)]
    exact ((Line.terminal k).outside_lo 0).trans (by simp [rightHead,h])

theorem downDiff (i) : W.l i ≠ W.u i := W.P.diff _

theorem downListing : Hamilton W.slope.Valid Flip W.l W.u :=
  to_full _ (W.h k (by omega)) W.downLeft W.downRight W.downDiff

theorem downNoJump : ¬ HasJump W.slope := by
  rintro ⟨i,j,h,b,mb,e⟩
  have eq := (W.low_head _ _ _).mp e
  have bound := W.cross (W.core i) (W.core j) h b mb eq
  change j.val = k+1 at bound
  omega

theorem downSingle : SingleForward W.slope W.u := by
  intro i hi b mb eq
  have en := (W.downRight i).2
  rw [rightHead,dite_eq_left hi] at eq en
  exact W.simple (W.core i) b _ mb (W.downRight i).1
    (((W.low_head _ _ _).mp eq).trans ((W.low_head _ _ _).mp en).symm)

def Extra (i : Fin k) (b : Nat) := b ∈ W.G.labels (W.core i) ∧
  ∃ j, W.G.head (W.core i) b = some (W.D.hi j)

theorem low_exit (i b) (ex : Exit W.slope i b) :
    (i = W.front ∧ b = W.l i) ∨ b = W.u i ∨ W.Extra i b := by
  rcases W.low_sink _ _ ex.2 with root | wall | outside
  · have ei : i = W.front := by
      by_cases z : i.val = 0
      · exact Fin.ext z
      have eq := W.sole (W.core i) b ⟨by simp [core]; omega,by simp [core]; omega,ex.1,root⟩
      change i.val = k at eq; omega
    refine .inl ⟨ei,W.simple (W.core i) b (W.l i) ex.1 (W.downLeft _).1 ?_⟩
    change _ = W.G.head (W.core i) (W.P.l (W.core i))
    rw [root,(W.P.left _).2,ei]
    rfl
  · have last : i.val+1=k := by
      by_cases e : i.val+1<k
      · have no := W.cross (W.core i) W.t e b ex.1 wall
        rw [W.t_val] at no; omega
      · omega
    refine .inr (.inl (W.simple (W.core i) b (W.u i) ex.1 (W.downRight _).1 ?_))
    change _ = W.G.head (W.core i) (W.P.c (W.core i))
    rw [wall,(W.P.forward _ (by simp [core]; omega)).2]
    simp [rightHead,core,t,D,Fin.ext_iff,last]; omega
  · exact .inr (.inr ⟨ex.1,outside⟩)

theorem extra_jump {i b} (h : W.Extra i b) : HasJump W.G := by
  obtain ⟨mb,j,eq⟩ := h
  exact ⟨W.core i,W.D.hi j,by simp [core,D]; omega,b,mb,eq⟩

theorem extra_exit {i b} (h : W.Extra i b) : Exit W.slope i b ∧ b ≠ W.l i ∧ b ≠ W.u i := by
  obtain ⟨mb,j,eq⟩ := h
  have out := (W.project_hi eq).1
  refine ⟨⟨mb,?_⟩,?_,?_⟩
  · change (Line.terminal k).outside (W.M.head (i.castAdd 1) b) = _
    rw [out]; rfl
  · intro e
    change b = W.P.l (W.core i) at e
    rw [e,(W.P.left _).2] at eq
    unfold leftHead at eq
    split at eq <;> simp [core,D,Fin.ext_iff] at eq <;> omega
  · intro e
    change b = W.P.c (W.core i) at e
    rw [e,(W.P.forward _ (by simp [core]; omega)).2] at eq
    unfold rightHead at eq
    split at eq <;> simp [core,D,Fin.ext_iff] at eq <;> omega

theorem fromJump (jump : HasJump W.G) : ∃ i b, W.Extra i b := by
  obtain ⟨i,j,h,b,mb,eq⟩ := jump
  have e := W.cross i j h b mb eq
  let s : Fin k := ⟨i.val,by omega⟩
  have si : W.core s = i := rfl
  have jt : j = W.D.hi 0 := Fin.ext (by simp [e,D])
  refine ⟨s,b,by rw [si]; exact mb,0,?_⟩
  rw [si,eq,jt]

theorem downSecond (nj : ¬ HasJump W.G) (x) (hx : W.slope.Valid x) (edge : Flip W.u x) :
    x = W.v := by
  obtain ⟨i,ne,other⟩ := edge
  have dep : Departs W.u x i :=
    ⟨fun j h => (other _ (by omega)).symm,Ne.symm ne⟩
  have ex := departure_exit _ W.downRight W.downNoJump W.downSingle hx dep
  rcases W.low_exit i _ ex with ⟨eq,left⟩ | er | extra
  · subst i
    funext j
    by_cases e : j = W.front
    · subst j; rw [left]; rfl
    · have nz : j.val ≠ 0 := fun h => e (Fin.ext h)
      exact (other j e).symm.trans (by simp [v,firstBreak,nz])
  · exact (ne er.symm).elim
  · exact (nj (W.extra_jump extra)).elim

end
end Pivot.Wall
