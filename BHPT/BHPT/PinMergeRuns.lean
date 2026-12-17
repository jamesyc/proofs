module
public import BHPT.PinMergePaths

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
variable {α : Type}

theorem degree_two_neighbors {step : α→α→Prop} (cap : TwoPorts step)
    (A : List α) (nd : A.Nodup) (x : α) (adj : ∀ y∈A,step x y) : A.length≤2 := by
  cases A with
  | nil => simp
  | cons a A =>
    cases A with
    | nil => simp
    | cons b A =>
      cases A with
      | nil => simp
      | cons c A =>
        have an := (List.nodup_cons.mp nd).1
        have bn := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
        have ba : b≠a := fun e => an (by simp [e])
        have ca : c≠a := fun e => an (by simp [e])
        have e := cap (adj a (by simp)) (adj b (by simp)) (adj c (by simp)) ba ca
        exact False.elim (bn (by simp [e]))

/-- A possible run for a first neighbor is chosen using only the
realized pair of matchings, before this round's deletion coins. -/
noncomputable def runChoice (step : α→α→Prop) (x a : α) (d : Nat) : Option (List α) := by
  classical
  exact if h : ∃ A,A.length=d ∧ Run step x (a::A) then
    some (a::Classical.choose h) else none

theorem run_choice_sound {step : α→α→Prop} {x a : α} {d : Nat} {L : List α}
    (e : runChoice step x a d=some L) : L.length=d+1 ∧ Run step x L := by
  classical
  unfold runChoice at e
  split at e
  · rename_i h
    have s := Classical.choose_spec h
    obtain rfl := Option.some.inj e
    exact ⟨by rw [List.length_cons,s.1],s.2⟩
  · cases e

theorem run_choice_complete {step : α→α→Prop} (sym : ∀ {x y},step x y→step y x)
    (cap : TwoPorts step) {x a : α} {d : Nat} {A : List α}
    (len : A.length=d) (run : Run step x (a::A)) :
    runChoice step x a d=some (a::A) := by
  classical
  unfold runChoice
  let ex := (show ∃ A,A.length=d ∧ Run step x (a::A) from ⟨A,len,run⟩)
  rw [dite_eq_left ex]
  have s := Classical.choose_spec ex
  rw [run_determined_by_first sym cap s.2 run (s.1.trans len.symm)]

noncomputable def neighborList (U : List α) (step : α→α→Prop) (x : α) : List α := by
  classical exact U.filter (fun y => decide (step x y))

noncomputable def fixedRuns (U : List α) (step : α→α→Prop) (x : α) (d : Nat) : List (List α) :=
  (neighborList U step x).filterMap (fun a => runChoice step x a d)

theorem neighbor_mem {U : List α} {step : α→α→Prop} {x y : α} :
    y∈neighborList U step x ↔ y∈U ∧ step x y := by
  classical simp [neighborList]

theorem fixed_runs_count (U : List α) (nd : U.Nodup) {step : α→α→Prop} (cap : TwoPorts step)
    (x : α) (d : Nat) : (fixedRuns U step x d).length≤2 := by
  classical
  have N : (neighborList U step x).Nodup := nd.filter _
  have D := degree_two_neighbors cap (neighborList U step x) N x (fun y hy => (neighbor_mem.mp hy).2)
  exact Nat.le_trans (List.length_filterMap_le _ _) D

theorem fixed_runs_sound {U : List α} {step : α→α→Prop} {x : α} {d : Nat} {L : List α}
    (h : L∈fixedRuns U step x d) : L.length=d+1 ∧ Run step x L := by
  obtain ⟨a,_,e⟩ := List.mem_filterMap.mp h
  exact run_choice_sound e

theorem fixed_runs_complete (U : List α) {step : α→α→Prop} (sym : ∀ {x y},step x y→step y x)
    (cap : TwoPorts step) (domain : ∀ {x y},step x y→y∈U)
    {x : α} {d : Nat} {L : List α} (len : L.length=d+1) (h : Run step x L) :
    L∈fixedRuns U step x d := by
  cases L with
  | nil => simp at len
  | cons a A =>
    have xa : step x a := by obtain ⟨⟨y,w⟩,_⟩ := h; exact w.1
    apply List.mem_filterMap.mpr
    refine ⟨a,neighbor_mem.mpr ⟨domain xa,xa⟩,run_choice_complete sym cap ?_ h⟩
    simpa only [List.length_cons,Nat.succ.injEq] using len

def Live (step : α→α→Prop) (keep : α→Bool) (x y : α) : Prop :=
  step x y ∧ keep x=true ∧ keep y=true

theorem live_walk_project {step : α→α→Prop} {keep : α→Bool} {x y : α} {L : List α}
    (h : Trajectory (Live step keep) x y L) :
    Trajectory step x y L ∧ L.all keep=true := by
  induction L generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons z L ih =>
    exact ⟨⟨h.1.1,(ih h.2).1⟩,by simp only [List.all_cons,h.1.2.2,(ih h.2).2,Bool.true_and]⟩

/-- Keeping a copy after testing its at most two fixed runs actually
ensures its surviving component is seen at bounded radius. No
separation of component explorations has yet been assumed. -/
theorem no_live_run_bounds_radius (U : List α) {step : α→α→Prop}
    (sym : ∀ {x y},step x y→step y x) (cap : TwoPorts step)
    (domain : ∀ {x y},step x y→y∈U) (keep : α→Bool) {x y : α} (d : Nat)
    (no : ∀ L∈fixedRuns U step x d,L.all keep=false)
    (conn : Connected (Live step keep) x y) :
    ∃ L,Trajectory (Live step keep) x y L ∧ L.length≤d := by
  obtain ⟨L,w,nd⟩ := connects_by_simple conn
  by_cases short : L.length≤d
  · exact ⟨L,w,short⟩
  · have run := run_take (show Run (Live step keep) x L from ⟨⟨y,w⟩,nd⟩) (d+1)
    obtain ⟨⟨z,C⟩,Cnd⟩ := run
    have asRun : Run step x (L.take (d+1)) := ⟨⟨z,(live_walk_project C).1⟩,Cnd⟩
    have len : (L.take (d+1)).length=d+1 := by rw [List.length_take,Nat.min_eq_left (by omega)]
    have present := fixed_runs_complete U sym cap domain len asRun
    have h := no _ present
    rw [(live_walk_project C).2] at h
    cases h

end BHPT.AtomPrep.PinMerge
