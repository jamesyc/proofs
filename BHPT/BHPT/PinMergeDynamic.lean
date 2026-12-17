module
public import BHPT.PinMergeRead

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {l r l' r' m : Nat} {α : Type}

theorem walk_rel_mono {R S : α→α→Prop} (q : ∀ {x y},R x y→S x y)
    {x y : α} {L : List α} (p : Trajectory R x y L) : Trajectory S x y L := by
  induction L generalizing x with
  | nil => exact p
  | cons z L ih => exact ⟨q p.1,ih p.2⟩

theorem walk_rel_local {R S : α→α→Prop} {x y : α} {L : List α}
    (p : Trajectory R x y L)
    (agree : ∀ u∈x::L,∀ v∈x::L,R u v→S u v) : Trajectory S x y L := by
  induction L generalizing x with
  | nil => exact p
  | cons z L ih =>
    exact ⟨agree x (by simp) z (by simp) p.1,
      ih p.2 (fun u hu v hv => agree u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩

theorem vertices_within {R : α→α→Prop} {x y : α} {L : List α} {d : Nat}
    (p : Trajectory R x y L) (bound : L.length≤d) (z : α) (mem : z∈x::L) :
    Within R d x z := by
  rcases List.mem_cons.mp mem with rfl|hz
  · exact radius_self _ _ _
  · obtain ⟨A,q,n⟩ := prefix_visit p hz
    exact ⟨A,q,Nat.le_trans n bound⟩

theorem bad_run_iff (M : PairedLayers l r m) (keep : Fin m→Bool) (x : Fin m) (d : Nat) :
    badRun M keep x d=true ↔
      ∃ L,L.length=d+1 ∧ Run M.clash x L ∧ L.all keep=true := by
  unfold badRun
  rw [List.any_eq_true]
  constructor
  · rintro ⟨L,h,k⟩
    exact ⟨L,(fixed_runs_sound h).1,(fixed_runs_sound h).2,k⟩
  · rintro ⟨L,len,h,k⟩
    exact ⟨L,fixed_runs_complete _ M.symm M.two_ports (fun {_ y} _ => List.mem_finRange y) len h,k⟩

/-- Stronger than locality for a frozen coloring: input matchings may
change at remote tokens. A fixed supergraph of *possible* clashes
controls the causal cone, so this applies between successive merge
layers where earlier sampled matchings differ. -/
theorem dynamic_round_reads (M : PairedLayers l r m) (M' : PairedLayers l' r' m)
    (possible : Fin m→Fin m→Prop)
    (sub : ∀ {a b},M.clash a b→possible a b) (sub' : ∀ {a b},M'.clash a b→possible a b)
    (x : Fin m) (d : Nat)
    (clashes : ∀ a b,Within possible (d+1) x a→Within possible (d+1) x b→
      (M.clash a b ↔ M'.clash a b)) (sameClass : M.oldClass x=M'.oldClass x)
    {keep keep' fair fair' : Fin m→Bool}
    (deletionAgree : ∀ y,Within possible (d+1) x y→keep y=keep' y)
    (classAgree : ∀ y,Within possible (d+1) x y→fair y=fair' y) :
    selected M keep fair x d=selected M' keep' fair' x d := by
  classical
  have kr : keep x=keep' x := deletionAgree _ (radius_self _ _ _)
  have br : badRun M keep x d=badRun M' keep' x d := by
    apply Bool.eq_iff_iff.mpr
    rw [bad_run_iff,bad_run_iff]
    constructor
    · rintro ⟨L,len,⟨⟨y,p⟩,nd⟩,live⟩
      have all := vertices_within (walk_rel_mono sub p) (Nat.le_of_eq len)
      refine ⟨L,len,⟨⟨y,walk_rel_local p (fun a ha b hb => (clashes a b (all a ha) (all b hb)).mp)⟩,nd⟩,?_⟩
      apply List.all_eq_true.mpr
      intro z hz
      rw [←deletionAgree z (all z (List.mem_cons_of_mem _ hz))]
      exact List.all_eq_true.mp live z hz
    · rintro ⟨L,len,⟨⟨y,p⟩,nd⟩,live⟩
      have all := vertices_within (walk_rel_mono sub' p) (Nat.le_of_eq len)
      refine ⟨L,len,⟨⟨y,walk_rel_local p (fun a ha b hb => (clashes a b (all a ha) (all b hb)).mpr)⟩,nd⟩,?_⟩
      apply List.all_eq_true.mpr
      intro z hz
      rw [deletionAgree z (all z (List.mem_cons_of_mem _ hz))]
      exact List.all_eq_true.mp live z hz
  have sameEligible : eligible M keep x d=eligible M' keep' x d := by unfold eligible; rw [kr,br]
  cases e : eligible M keep x d
  · simp only [selected,←sameEligible,e,Bool.false_and]
  · have e' : eligible M' keep' x d=true := sameEligible.symm.trans e
    have C (y : Fin m) :
        Connected (Links M keep) x y ↔ Connected (Links M' keep') x y := by
      constructor
      · intro h
        obtain ⟨L,p,len⟩ := eligible_has_short_component M keep d e h
        have pr : Trajectory possible x y L := walk_rel_mono (fun q => sub q.1) p
        have all := vertices_within pr (show L.length≤d+1 by omega)
        apply connect_of_walk (L := L)
        apply walk_rel_local p
        intro a ha b hb k
        exact ⟨(clashes a b (all a ha) (all b hb)).mp k.1,
          (deletionAgree a (all a ha)) ▸ k.2.1,(deletionAgree b (all b hb)) ▸ k.2.2⟩
      · intro h
        obtain ⟨L,p,len⟩ := eligible_has_short_component M' keep' d e' h
        have pr : Trajectory possible x y L := walk_rel_mono (fun q => sub' q.1) p
        have all := vertices_within pr (show L.length≤d+1 by omega)
        apply connect_of_walk (L := L)
        apply walk_rel_local p
        intro a ha b hb k
        exact ⟨(clashes a b (all a ha) (all b hb)).mpr k.1,
          (deletionAgree a (all a ha)).symm ▸ k.2.1,(deletionAgree b (all b hb)).symm ▸ k.2.2⟩
    have reach : reachable M keep x=reachable M' keep' x := by
      unfold reachable
      apply List.filter_congr
      intro a _
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using C a
    have repEq : rep M keep x=rep M' keep' x := by unfold rep; rw [reach]
    obtain ⟨L,p,len⟩ := eligible_has_short_component M keep d e (reachable_mem.mp (rep_mem M keep x))
    have z := classAgree _ ⟨L,walk_rel_mono (fun h => sub h.1) p,by omega⟩
    simp only [selected,e,e',Bool.true_and,sameClass,←repEq,z]

end BHPT.AtomPrep.PinMerge
