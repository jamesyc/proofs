module
public import BHPT.PathChestBridgeFee

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

open Vacancy Round
variable {v : Data b} {Y : ArcStock b} {D : List (Trio b)}
  {ε g : Rat} {Z : List (Fin b)} {x y : Site b}

theorem shared_count (I : List (Fin b)) (Y : ArcStock b) (r : Bool) {x y : Site b}
    (same : x.1 = y.1) :
    (shared Y I r x y).length = I.countP (canSee Y (sector r x) [x,y]) := by
  have a : sector r y = sector r x := by unfold sector;rw [same]
  have eq : (shared Y I r x y) = I.filter (canSee Y (sector r x) [x,y]) := by
    unfold shared wing
    rw [List.filter_filter]
    apply List.filter_congr
    -- The two membership tests are made on the *same* inner list.
    intro z hz
    exact Bool.eq_iff_iff.mpr (by
      simp [canSee,a,hz,and_comm])
  rw [eq,List.countP_eq_length_filter]

theorem common_upper (a : Sweep v Z ε g D) (q : Cleared v D ε Y) (rate : 0 ≤ v.ρ)
    (hx : x ∈ sites v.O) (hy : y ∈ sites v.O) (same : x.1 = y.1) (ne : x ≠ y) (r) :
    ((shared Y v.I r x y).length : Rat) ≤ v.ρ*v.ρ*mass v.I+(ε+mass v.I*(2*g)) := by
  rw [shared_count _ _ _ same]
  exact Rat.le_trans (neighbours_mono q.sub _ _ _)
    (a.shared rate hx hy (opposite_side r x) (by rw [←same];exact opposite_side r x) ne)

theorem projected_count {I O : List (Fin b)} (Y : ArcStock b) (t : Watch b)
    (simple : O.Nodup) :
    ((sites O).countP (relevant Y I t) : Rat) ≤
      Round.neighbours Y t.1.1 O [(sector t.2.1 t.1,t.2.2)] := by
  let F := (sites O).filter (relevant Y I t)
  have p : ∀ u ∈ F, u.1 = t.1.1 ∧ t.2.2 ∈ wing Y I u t.2.1 :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have nd : (F.map Prod.snd).Nodup := nodup_key ((site_nd simple).filter _)
    (fun _ ha _ hb eq => Prod.ext ((p _ ha).1.trans (p _ hb).1.symm) eq)
  apply Rat.natCast_le_natCast.mpr
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,←List.length_map (f:=Prod.snd)]
  apply nd.length_le_of_subset
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  have a : sector t.2.1 u = sector t.2.1 t.1 := by unfold sector;rw [(p u hu).1]
  have h := (List.mem_filter.mp (p u hu).2).2
  simp only [canSee,List.all_cons,List.all_nil,Bool.and_true,a] at h
  refine List.mem_filter.mpr ⟨at_site.mp (List.mem_filter.mp hu).1,?_⟩
  simp only [canSee,List.all_cons,List.all_nil,Bool.and_true,←(p u hu).1]
  exact (symm_link ..).trans h

theorem relevant_upper (a : Sweep v Z ε g D) (s : Split v)
    (q : Cleared v D ε Y) (rate : 0 ≤ v.ρ) (t : Watch b) (hi : t.2.2 ∈ v.I) :
    ((sites v.O).countP (relevant Y v.I t) : Rat) ≤ v.ρ*mass v.O+(ε+mass v.O*g) := by
  have nd := (List.nodup_append.mp s.simple).2.1
  refine Rat.le_trans (projected_count Y t nd) (Rat.le_trans (neighbours_mono q.sub _ _ _) ?_)
  exact a.lone rate (Ne.symm (opposite_side _ _)) (inner_site v hi)
    (right_sample v Z) (fun _ h => .inr ⟨h,hi⟩)

end BHPT.PathCase.Engine.Clear
