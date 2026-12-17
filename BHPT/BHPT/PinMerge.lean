module
public import BHPT.PinMergeRuns

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor
variable {l r m : Nat}

/-- Physical tokens are distinct indices even for repeated copies of
one pin choice. Opposite old colors may share the two real ports. -/
structure PairedLayers (l r m : Nat) where
  line : Fin m→Line l r
  oldClass : Fin m→Bool
  opposite : ∀ {x y},x≠y→∀ u,touch u (line x)→touch u (line y)→oldClass x≠oldClass y

def PairedLayers.clash (M : PairedLayers l r m) (x y : Fin m) : Prop :=
  x≠y ∧ ∃ u,touch u (M.line x) ∧ touch u (M.line y)

theorem PairedLayers.symm (M : PairedLayers l r m) {x y : Fin m} (h : M.clash x y) :
    M.clash y x := by
  obtain ⟨ne,u,a,b⟩ := h
  exact ⟨ne.symm,u,b,a⟩

theorem opposite_eq {a b c : Bool} (x : a≠b) (y : a≠c) : b=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem PairedLayers.two_ports (M : PairedLayers l r m) : TwoPorts M.clash := by
  intro p x a b P A B np nb
  obtain ⟨pn,u,xu,pu⟩ := P
  obtain ⟨an,v,xv,av⟩ := A
  obtain ⟨bn,w,xw,bw⟩ := B
  have ca := opposite_eq (M.opposite pn u xu pu) (M.opposite an v xv av)
  have cb := opposite_eq (M.opposite pn u xu pu) (M.opposite bn w xw bw)
  have disjA : v≠u := by
    intro q
    exact M.opposite np v av (q.symm ▸ pu) ca.symm
  have disjB : w≠u := by
    intro q
    exact M.opposite nb w bw (q.symm ▸ pu) cb.symm
  have vw : v=w := by
    rcases xu with eu|eu
    · have vR := xv.resolve_left (fun e => disjA (e.trans eu.symm))
      have wR := xw.resolve_left (fun e => disjB (e.trans eu.symm))
      exact vR.trans wR.symm
    · have vL := xv.resolve_right (fun e => disjA (e.trans eu.symm))
      have wL := xw.resolve_right (fun e => disjB (e.trans eu.symm))
      exact vL.trans wL.symm
  apply Classical.byContradiction
  intro ne
  exact M.opposite ne v av (vw.symm ▸ bw) (ca.symm.trans cb)

def Links (M : PairedLayers l r m) (keep : Fin m→Bool) : Fin m→Fin m→Prop :=
  Live M.clash keep

theorem live_symm (M : PairedLayers l r m) (keep : Fin m→Bool) {x y : Fin m}
    (a : Links M keep x y) : Links M keep y x :=
  ⟨M.symm a.1,a.2.2,a.2.1⟩

noncomputable def reachable (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) : List (Fin m) := by
  classical
  exact (List.finRange m).filter (fun y => decide (Connected (Links M keep) x y))

theorem reachable_mem {M : PairedLayers l r m} {keep : Fin m→Bool} {x y : Fin m} :
    y∈reachable M keep x ↔ Connected (Links M keep) x y := by
  classical simp [reachable]

theorem reachable_eq (M : PairedLayers l r m) (keep : Fin m→Bool) {x y : Fin m}
    (h : Connected (Links M keep) x y) : reachable M keep x=reachable M keep y := by
  classical
  unfold reachable
  apply List.filter_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨connect_trans (connect_symm (live_symm M keep) h),connect_trans h⟩

noncomputable def rep (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) : Fin m :=
  (reachable M keep x).head?.getD x

theorem rep_mem (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) :
    rep M keep x∈reachable M keep x := by
  have hx : x∈reachable M keep x := reachable_mem.mpr (.same x)
  cases h : reachable M keep x with
  | nil => rw [h] at hx; cases hx
  | cons t L =>
    rw [rep,h]
    exact List.mem_cons_self

theorem rep_eq (M : PairedLayers l r m) (keep : Fin m→Bool) {x y : Fin m}
    (h : Connected (Links M keep) x y) : rep M keep x=rep M keep y := by
  have eq := reachable_eq M keep h
  have u : reachable M keep x≠[] := List.ne_nil_of_mem (reachable_mem.mpr (.same x))
  unfold rep
  rw [←eq]
  cases k : reachable M keep x with
  | nil => exact False.elim (u k)
  | cons t L => rfl

noncomputable def badRun (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) (d : Nat) : Bool :=
  (fixedRuns (List.finRange m) M.clash x d).any (fun L => L.all keep)

noncomputable def eligible (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) (d : Nat) : Bool :=
  keep x && !(badRun M keep x d)

noncomputable def selected (M : PairedLayers l r m) (keep fair : Fin m→Bool) (x : Fin m) (d : Nat) : Bool :=
  eligible M keep x d && (fair (rep M keep x) == M.oldClass x)

/-- At a real physical edge and a real guest slot, no two retained
copies survive the fair component decision. -/
theorem selected_legal (M : PairedLayers l r m) (keep fair : Fin m→Bool) (d : Nat)
    {x y : Fin m} (h : M.clash x y) (a : selected M keep fair x d=true)
    (b : selected M keep fair y d=true) : False := by
  have ax := Bool.and_eq_true_iff.mp a
  have byy := Bool.and_eq_true_iff.mp b
  have xx := (Bool.and_eq_true_iff.mp ax.1).1
  have yy := (Bool.and_eq_true_iff.mp byy.1).1
  have eq := rep_eq M keep (.next ⟨h,xx,yy⟩ (.same y))
  have colx := beq_iff_eq.mp ax.2
  have coly := beq_iff_eq.mp byy.2
  rw [←eq] at coly
  obtain ⟨different,u,px,py⟩ := h
  exact M.opposite different u px py (colx.symm.trans coly)

theorem eligible_has_short_component (M : PairedLayers l r m) (keep : Fin m→Bool) (d : Nat)
    {x y : Fin m} (e : eligible M keep x d=true) (h : Connected (Links M keep) x y) :
    ∃ L,Trajectory (Links M keep) x y L ∧ L.length≤d := by
  have q := (Bool.and_eq_true_iff.mp e).2
  have no : badRun M keep x d=false := by cases h : badRun M keep x d <;> simp [h] at q ⊢
  exact no_live_run_bounds_radius _ M.symm M.two_ports (fun {_ y} _ => List.mem_finRange y)
    keep d (fun L hz => by
      have noL := List.any_eq_false.mp no L hz
      cases q : L.all keep <;> simp [q] at noL ⊢) h

end BHPT.AtomPrep.PinMerge
