module
public import BHPT.PinMerge

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
variable {l r m : Nat}

def Within (step : α→α→Prop) (d : Nat) (x y : α) : Prop :=
  ∃ L,Trajectory step x y L ∧ L.length≤d

theorem radius_self (step : α→α→Prop) (d : Nat) (x : α) : Within step d x x :=
  ⟨[],rfl,Nat.zero_le _⟩

theorem prefix_visit {step : α→α→Prop} {x y z : α} {L : List α}
    (p : Trajectory step x y L) (zL : z∈L) : Within step L.length x z := by
  induction L generalizing x with
  | nil => cases zL
  | cons a A ih =>
    rcases List.mem_cons.mp zL with e|e
    · subst z
      exact ⟨[a],⟨p.1,rfl⟩,by simp⟩
    · obtain ⟨B,w,b⟩ := ih p.2 e
      exact ⟨a::B,⟨p.1,w⟩,by simp only [List.length_cons]; omega⟩

theorem exact_round_reads (M : PairedLayers l r m) (d : Nat) (x : Fin m)
    {keep keep' fair fair' : Fin m→Bool}
    (deletionAgree : ∀ y,Within M.clash (d+1) x y→keep y=keep' y)
    (classAgree : ∀ y,Within M.clash d x y→fair y=fair' y) :
    selected M keep fair x d=selected M keep' fair' x d := by
  classical
  have kept : keep x=keep' x := deletionAgree x (radius_self _ _ _)
  have run : badRun M keep x d=badRun M keep' x d := by
    have eq L (hL : L∈fixedRuns (List.finRange m) M.clash x d) : L.all keep=L.all keep' := by
      have h := fixed_runs_sound hL
      obtain ⟨⟨y,w⟩,_⟩ := h.2
      have same z (hz : z∈L) : keep z=keep' z :=
        deletionAgree z (by rw [←h.1]; exact prefix_visit w hz)
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun a z hz => (same z hz).symm ▸ a z hz,fun a z hz => same z hz ▸ a z hz⟩
    unfold badRun
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨L,h,pos⟩ => ⟨L,h,eq L h ▸ pos⟩,fun ⟨L,h,pos⟩ => ⟨L,h,(eq L h).symm ▸ pos⟩⟩
  have e : eligible M keep x d=eligible M keep' x d := by unfold eligible; rw [kept,run]
  cases k : eligible M keep x d
  · simp only [selected,k,←e,Bool.false_and]
  · have k' : eligible M keep' x d=true := e.symm.trans k
    have transport : ∀ {a b : Fin m} {L : List (Fin m)} {f f' : Fin m→Bool},
        Trajectory (Links M f) a b L→
        (∀ z∈a::L,f z=f' z)→Trajectory (Links M f') a b L := by
      intro a b L f f' h same
      induction L generalizing a with
      | nil => exact h
      | cons t L ih =>
        obtain ⟨⟨p,u,v⟩,w⟩ := h
        refine ⟨⟨p,?_,?_⟩,ih w (fun z hz => same z (List.mem_cons_of_mem _ hz))⟩
        · rw [←same a (by simp)]; exact u
        · rw [←same t (by simp)]; exact v
    have equivalent (y : Fin m) : Connected (Links M keep) x y ↔ Connected (Links M keep') x y := by
      constructor
      · intro c
        obtain ⟨L,w,size⟩ := eligible_has_short_component M keep d k c
        have R := (live_walk_project w).1
        apply connect_of_walk (L := L)
        apply transport w
        intro z hz
        apply deletionAgree
        rcases List.mem_cons.mp hz with rfl|hz
        · exact radius_self _ _ _
        · obtain ⟨A,p,s⟩ := prefix_visit R hz
          exact ⟨A,p,by omega⟩
      · intro c
        obtain ⟨L,w,size⟩ := eligible_has_short_component M keep' d k' c
        have R := (live_walk_project w).1
        apply connect_of_walk (L := L)
        apply transport w
        intro z hz
        apply Eq.symm
        apply deletionAgree
        rcases List.mem_cons.mp hz with rfl|hz
        · exact radius_self _ _ _
        · obtain ⟨A,p,s⟩ := prefix_visit R hz
          exact ⟨A,p,by omega⟩
    have reach : reachable M keep x=reachable M keep' x := by
      unfold reachable
      apply List.filter_congr
      intro z _
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using equivalent z
    have repSame : rep M keep x=rep M keep' x := by unfold rep; rw [reach]
    have rr := eligible_has_short_component M keep d k (reachable_mem.mp (rep_mem M keep x))
    obtain ⟨L,hL,size⟩ := rr
    have cf := classAgree (rep M keep x) ⟨L,(live_walk_project hL).1,size⟩
    simp only [selected,k,k',Bool.true_and,←repSame,cf]

end BHPT.AtomPrep.PinMerge
