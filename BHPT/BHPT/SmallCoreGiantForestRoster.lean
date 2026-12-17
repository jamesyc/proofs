module
public import BHPT.SmallCoreGiantForestFamily
public import BHPT.SmallCoreGiantLeaves

@[expose] public section

namespace BHPT.SmallCore.HighPivotPlacement

variable {F : Family g} {cut : Nat}
  (pivot : (i : Fin g)→Option (Fin (F i).order))
  (root : (i : Fin g)→Fin (F i).order)

noncomputable def lowGiantRoster (i : Fin g) : List (Fin (F i).order) := by
  classical
  exact (List.finRange _).filter (fun v => decide
    (v∉seedLive F cut pivot i ∧ v∉withheldLeaves (F i).graph (root i)))

theorem giant_roster_mem (i : Fin g) (v : Fin (F i).order) :
    v∈lowGiantRoster (cut:=cut) pivot root i ↔
      v∉seedLive F cut pivot i ∧ v∉withheldLeaves (F i).graph (root i) := by
  classical
  simp [lowGiantRoster,List.mem_finRange]

theorem giant_roster_nodup (i : Fin g) :
    (lowGiantRoster (cut:=cut) pivot root i++seedLive F cut pivot i).Nodup := by
  classical
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _,seed_live_nodup i,?_⟩
  rintro a am b bm rfl
  exact ((giant_roster_mem pivot root i a).mp am).1 bm

theorem giant_roster_low (i : Fin g) (is : pivot i=some (root i))
    {v : Fin (F i).order} (vm : v∈lowGiantRoster (cut:=cut) pivot root i) :
    (F i).graph.degree v≤cut := by
  have nf := ((giant_roster_mem pivot root i v).mp vm).1
  apply Nat.le_of_not_gt
  intro large
  have nr : v≠root i := by
    rintro rfl
    exact nf ((mem_seed_live i (root i)).mpr (.inl is))
  have keep : keepNonpivot F pivot i v=true := by
    rw [keepNonpivot,is]
    exact decide_eq_true (fun he => nr (Option.some.inj he))
  exact nf ((mem_seed_live i v).mpr (.inr ((mem_highSites F cut _ _).mpr ⟨large,keep⟩)))

theorem giant_roster_exact (i : Fin g) (cutPositive : 1≤cut) (is : pivot i=some (root i)) :
    (lowGiantRoster (cut:=cut) pivot root i++seedLive F cut pivot i++
      withheldLeaves (F i).graph (root i)).Perm (List.finRange (F i).order) := by
  classical
  let rare := withheldLeaves (F i).graph (root i)
  have nd : (lowGiantRoster (cut:=cut) pivot root i++seedLive F cut pivot i++rare).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨giant_roster_nodup pivot root i,withheld_distinct _ _,?_⟩
    rintro v vm u ur rfl
    rcases List.mem_append.mp vm with vl|vf
    · exact ((giant_roster_mem pivot root i _).mp vl).2 ur
    obtain ⟨degree,edge⟩ := withheld_degree (F i).graph (root i) v ur
    rcases (mem_seed_live i v).mp vf with vp|vh
    · have vr : v=root i := Option.some.inj (vp.symm.trans is)
      exact (F i).graph.adj_irrefl _ (vr ▸ edge)
    · have h := (mem_highSites F cut _ _).mp vh |>.1
      change cut<(F i).graph.degree v at h
      omega
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro v
  simp only [List.mem_append,List.mem_finRange,iff_true]
  by_cases f : v∈seedLive F cut pivot i
  · exact .inl (.inr f)
  by_cases r : v∈rare
  · exact .inr r
  exact .inl (.inl ((giant_roster_mem pivot root i v).mpr ⟨f,r⟩))

theorem giant_roster_size (i : Fin g) (cutPositive : 1≤cut) (is : pivot i=some (root i))
    (n spare : Nat) (fit : (F i).size≤n) (ss : spare≤n)
    (giant : GiantPivot (F i) n spare (root i)) :
    (lowGiantRoster (cut:=cut) pivot root i).length<2*spare := by
  have eq := (giant_roster_exact (cut:=cut) pivot root i cutPositive is).length_eq
  simp only [List.length_append,List.length_finRange] at eq
  have seeded := List.length_pos_of_mem ((mem_seed_live i (root i)).mpr (Or.inl is) :
    root i∈seedLive F cut pivot i)
  have bound := giant_forest_order (F i) n spare fit ss giant
  omega

end BHPT.SmallCore.HighPivotPlacement
