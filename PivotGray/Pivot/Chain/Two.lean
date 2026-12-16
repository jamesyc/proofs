module
public import Pivot.Chain.CyclicEntry
public import Pivot.Chain.Types
public import Pivot.Chain.Boundary

/-! # Two colours at the ends of a clockwise line

The red root is the old sink; the blue root is the promoted last vertex.
The reflected network `T` describes rows whose penultimate vertex reaches
blue.  Freezing the last choice of `T` to its closing step gives `base`.
No simplicity assumption is made at the intervening positions.

In §6.1 the original line has g+2 positions. After reflection the
last coordinate is the paper’s m = g+1. Contracting the choice there
retains the label from g to m with new head at the first position;
see `bc`. For g = 1 this is an unusable loop.
-/
@[expose] public section
namespace Pivot
open Line

structure Two (g : Nat) where
  P : Ring (g+1)
  e : Nat
  exit : P.LastExit e
  ends : OnlyEnds P.G P.l (P.ray e)
  unique : ∀ a ∈ P.G.labels (Fin.last (g+1)),
    P.G.head (Fin.last (g+1)) a = some 0 → a = P.c (Fin.last (g+1))
  jump : HasJump P.G
  h : ∀ j, j ≤ g+2 → H j

namespace Two
noncomputable section
variable {g : Nat} (D : Two g)

abbrev G := D.P.G
abbrev r := D.P.ray D.e
abbrev u := D.P.l ∘ Fin.castAdd 1
abbrev v := D.r ∘ Fin.castAdd 1
abbrev last := D.P.c (Fin.last (g+1))

include D in
theorem pos : 0 < g := by have := D.P.size; omega

theorem right : Right D.G D.r := by
  intro i
  by_cases hi : i.val < g+1
  · rw [r,D.P.ray_before _ i hi]; exact D.P.forward _ (by omega)
  · have ei : i = Fin.last (g+1) := Fin.ext (by simp; omega)
    subst i
    rw [r,D.P.ray_last]
    exact ⟨D.exit.1,D.exit.2.trans (by simp [rightHead])⟩

theorem diff (i : Fin (g+2)) : D.P.l i ≠ D.r i := by
  intro eq
  have e := (D.P.left i).2
  rw [eq,(D.right i).2] at e
  exact left_right_ne (by omega) e.symm

theorem closing : D.last ∈ D.G.labels (Fin.last (g+1)) ∧
    D.G.head (Fin.last (g+1)) D.last = some 0 := D.P.closing _ rfl

theorem sep : D.e ≠ D.last := by
  intro eq
  have ne := D.exit.2
  rw [eq,D.closing.2] at ne
  contradiction

abbrev V := Vzone D.G (Nat.zero_lt_succ g)
abbrev W := Wzone D.G (Nat.zero_lt_succ g)
abbrev T := mirror D.W
abbrev z := reflect D.v
abbrev U := reflect D.u
abbrev fixed := Wfixed D.G (Nat.zero_lt_succ g) D.P.l
abbrev minus := Nonclosing D.T D.U

abbrev base := D.T.interior (interval g 1) (D.U ∘ Fin.natAdd g)
abbrev low := D.z ∘ Fin.castAdd 1
abbrev high := D.U ∘ Fin.castAdd 1
def link (b : State g) := reflect (addLast b (D.U (Fin.last g)))
abbrev x := D.link D.low
abbrev bridge := D.link (firstBreak D.low D.high)

theorem tz : Left D.T D.z := mirror_left _ (zone_right _ _ D.right)
theorem tu : Forward D.T D.U := mirror_forward _ (zone_backward _ _ _ D.P.left)
theorem tc : Closing D.T D.U := zone_closing _ _ D.P.left
theorem td (i : Fin (g+1)) : D.z i ≠ D.U i := Ne.symm (D.diff _)
theorem bl : Left D.base D.low := int_left _ D.tz _
theorem bf : Forward D.base D.high := int_forward _ D.tu _
theorem bc : Closing D.base D.high := int_close_final _ D.tu D.tc (by decide) D.pos

@[simp] theorem u_zero : D.u 0 = D.P.a := rfl
@[simp] theorem U_last : D.U (Fin.last g) = D.P.a := by simp [U,reflect]; rfl
@[simp] theorem link_zero (b : State g) : D.link b 0 = D.P.a := by
  simp [link,reflect]

theorem link_rev (b : State g) (i : Fin g) : D.link b (i.castAdd 1).rev = b i := by
  simp [link,reflect]

theorem link_inj {a b : State g} (h : D.link a = D.link b) : a = b :=
  funext fun i => by rw [← D.link_rev a i,h,D.link_rev]

theorem link_flip {a b : State g} (edge : Flip a b) : Flip (D.link a) (D.link b) :=
  flip_reflect (addLast_flip (.inl ⟨edge,rfl⟩))

@[simp] theorem link_high : D.link D.high = D.u := by
  rw [link,high,addLast_eta,U,reflect_twice]

theorem x_pos (i : Fin (g+1)) (hi : i.val > 0) : D.x i = D.v i := by
  let j : Fin g := ⟨i.rev.val,by simp [Fin.val_rev]; omega⟩
  have e : j.castAdd 1 = i.rev := rfl
  change addLast _ _ i.rev = _
  rw [← e,addLast_low]
  change D.v (j.castAdd 1).rev = _
  rw [e,Fin.rev_rev]

theorem x_end : addLast D.x D.last = D.P.E := by
  funext i
  cases i using Fin.addCases with
  | left j =>
    rw [addLast_low,Ring.E,firstBreak]
    simp only [Fin.val_castAdd]
    by_cases e : j.val = 0
    · rw [ite_eq_left e,show j = 0 from Fin.ext e]
      exact D.link_zero D.low
    · rw [ite_eq_right e,D.x_pos _ (by omega)]
      exact D.P.ray_before _ _ (by simp)
  | right j =>
    have e : j = 0 := by omega
    subst j
    change addLast _ _ (Fin.last (g+1)) = _
    rw [addLast_high,Ring.E,firstBreak,ite_eq_right (by simp)]
    rfl

theorem x_clique (a : State (g+1)) (ha : CoreEq a D.z)
    (valid : D.G.Valid (addLast (reflect a) D.e)) :
    D.P.K D.e (addLast (reflect a) D.e) := by
  refine ⟨valid,?_⟩
  intro i hi
  cases i using Fin.addCases with
  | left j =>
    rw [addLast_low,reflect,Function.comp_apply,ha j.rev (by simp only [Fin.val_castAdd] at hi; simp [Fin.val_rev]; omega)]
    simp [z,reflect,v,r]
  | right j =>
    have e : j = 0 := by omega
    subst j
    change addLast _ _ (Fin.last (g+1)) = D.P.ray _ (Fin.last (g+1))
    simp

theorem x_clique' (valid : D.G.Valid (addLast D.x D.e)) :
    D.P.K D.e (addLast D.x D.e) := by
  refine D.x_clique (addLast D.low (D.U (Fin.last g))) ?_ valid
  intro i hi
  exact addLast_low _ _ ⟨i.val,by omega⟩

theorem link_valid (b : State g) :
    D.T.Valid (addLast b (D.U (Fin.last g))) ↔ D.base.Valid b := by
  have outside : (D.T.exterior (interval g 1)).Valid (D.U ∘ Fin.natAdd g) := by
    have hp := ext_final D.T D.tu (final_closing D.T D.tc D.pos)
    apply valid_left
    intro j
    have e : j = 0 := by omega
    subst j
    exact ⟨(hp _).1,(hp _).2.trans rfl⟩
  have eq : (fun _ : Fin 1 => D.U (Fin.last g)) = D.U ∘ Fin.natAdd g := by
    funext j
    have e : j = 0 := by omega
    subst j; rfl
  rw [addLast,eq,Net.pasted_valid,and_iff_right outside]

theorem fixed_iff (w : State (g+1)) :
    D.fixed w ↔ ∃ b, D.base.Valid b ∧ D.link b = w := by
  constructor
  · rintro ⟨ok,e⟩
    have ek : reflect w (Fin.last g) = D.U (Fin.last g) := by
      rw [U_last,reflect,Function.comp_apply,Fin.rev_last]; exact e
    have eq := addLast_eta (reflect w)
    rw [ek] at eq
    refine ⟨_,(D.link_valid _).mp (by rw [eq]; exact mirror_valid _ ok),?_⟩
    rw [link,eq,reflect_twice]
  · rintro ⟨b,hb,rfl⟩
    refine ⟨?_,D.link_zero _⟩
    have y := mirror_valid D.T ((D.link_valid b).mpr hb)
    unfold T at y
    rw [mirror_twice] at y
    exact y

theorem rows :
    ∃ b, Break D.base D.high b ∧ Hamilton D.fixed Flip D.x (D.link b) := by
  obtain ⟨b,br,p⟩ := oneEndedB D.pos (fun j hj => D.h j (by omega))
    D.base D.low D.high D.bl D.bf D.bc (fun _ => D.td _)
  exact ⟨b,br,p.map D.link (fun _ _ _ _ => D.link_inj)
    (fun _ _ _ _ => D.link_flip) D.fixed_iff⟩

theorem link_break {b : State g} (br : Break D.base D.high b) : Flip D.u (D.link b) := by
  rw [← D.link_high]
  exact D.link_flip (break_flip D.base D.bf D.bc br)

/-- A break at the first reflected position may use any copy of the
blue exit there. Its original-coordinate counterpart is another right
step at the penultimate vertex. -/
theorem first_bridge {b : State g} (br : Break D.base D.high b)
    (no : ¬ InternalExit D.T) :
    ∃ s, Right D.G s ∧ bridgeRow (Nat.zero_lt_succ g) D.P.l s = D.link b := by
  obtain ⟨i,ex,eq⟩ := br
  have hx := final_exit D.T D.tu D.tc ex
  have hi : i.val = 0 := by
    by_cases e : 0 < i.val
    · exact False.elim (no ⟨i.castAdd 1,e,by simp,_,hx⟩)
    · omega
  let d := lastPos (g+1) (Nat.zero_lt_succ g)
  let t := d.castAdd 1
  have ed : d = Fin.last g := by have := lastPos_spec (n := g+1) (Nat.zero_lt_succ g); apply Fin.ext; simp [d,lastPos]
  have ei : (i.castAdd 1).rev = d := by rw [ed]; simp [Fin.ext_iff,Fin.val_rev,hi]
  have eb : D.link b d = b i := by rw [← ei,D.link_rev]
  have eb' : ∀ j, j ≠ d → D.link b j = D.u j := by
    intro j hj
    rw [← D.link_high]
    have neq : j.rev ≠ i.castAdd 1 := by
      intro e
      apply hj
      simpa using (congrArg Fin.rev e).trans ei
    change addLast _ _ j.rev = addLast _ _ j.rev
    generalize j.rev = v at *
    cases v using Fin.addCases with
    | left q =>
      rw [addLast_low,addLast_low,eq q (by intro e; subst q; contradiction)]
    | right q =>
      have e : q = 0 := by omega
      subst q; exact (addLast_high _ _).trans (addLast_high _ _).symm
  have hblue : D.G.head t (b i) = some (Fin.last (g+1)) := by
    have h := hx.2
    change (D.W.head (i.castAdd 1).rev (b i)).map Fin.rev = none at h
    rw [ei] at h
    have hh : D.W.head d (b i) = none := Option.map_eq_none_iff.mp h
    cases he : D.G.head t (b i) with
    | none =>
      have e := D.G.redirect_none (terminal (g+1)) d (· ≠ none) (j := d) he
      rw [show D.W.head d (b i) = _ from e] at hh
      simp [Split.gate] at hh
    | some j =>
      cases j using Fin.addCases with
      | left q =>
        have e := D.G.redirect_hi (terminal (g+1)) d (· ≠ none) (j := d) (i := q) he
        rw [show D.W.head d (b i) = _ from e] at hh
        contradiction
      | right q =>
        have hq : q = 0 := by omega
        subst q; rfl
  let s := Chain.set D.r t (b i)
  have right : Right D.G s := by
    intro j
    by_cases e : j = t
    · subst j; rw [show s t = b i from Chain.set_self _ _ _]
      refine ⟨?_,hblue.trans ((penultimate_head D.G _ D.right).symm.trans (D.right t).2)⟩
      have h := hx.1
      change b i ∈ D.G.labels ((i.castAdd 1).rev.castAdd 1) at h
      rw [ei] at h; exact h
    · rw [show s j = _ from Chain.set_other D.r e _]; exact D.right _
  refine ⟨s,right,?_⟩
  funext j
  by_cases e : j = d
  · subst j; rw [eb]; exact (Chain.set_self _ _ _).trans (Chain.set_self _ _ _)
  · rw [eb' j e]; exact Chain.set_other _ e _

theorem usual_bridge :
    bridgeRow (Nat.zero_lt_succ g) D.P.l D.r = D.bridge := by
  let d := lastPos (g+1) (Nat.zero_lt_succ g)
  have ed : d = Fin.last g := by have := lastPos_spec (n := g+1) (Nat.zero_lt_succ g); apply Fin.ext; simp [d,lastPos]
  funext j
  by_cases e : j = d
  · subst j
    have gp := D.pos
    let z : Fin g := ⟨0,gp⟩
    have ez : (z.castAdd 1).rev = d := by
      rw [ed]; simp [z]
    have e1 : D.bridge d = D.v d := by
      change D.link _ d = D.v d
      rw [← ez,D.link_rev,firstBreak,ite_eq_left (by rfl)]
      rfl
    rw [e1]
    exact Chain.set_self _ _ _
  · have ep : j.rev.val ≠ 0 := by rw [ed] at e; simp [Fin.ext_iff] at e; simp [Fin.val_rev]; omega
    rw [show bridgeRow _ _ _ j = D.u j from Chain.set_other _ e _,← D.link_high]
    change addLast _ _ j.rev = addLast _ _ j.rev
    generalize j.rev = q at *
    change Fin (g+1) at q
    cases q using Fin.addCases with
    | left q =>
      rw [addLast_low,addLast_low,firstBreak,ite_eq_right (show q.val ≠ 0 from ep)]
    | right q =>
      have e : q = 0 := by omega
      subst q; exact (addLast_high _ _).trans (addLast_high _ _).symm

end
end Two
end Pivot
