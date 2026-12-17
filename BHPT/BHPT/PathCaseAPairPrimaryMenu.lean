module
public import BHPT.PathCaseAPairNewPaint
public import BHPT.PhysicalNewFee

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
open NewPrimaryProbe
variable {v g K c r w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (S : SeatPlan R v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c} (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (within : ∀ i,(F i).order≤v) (v0 : 0<v)
    {K₁ : Rat} (a0 : 0≤K₁) (Laws : ∀ a y z,(S.law a).joint (y,z)≤K₁)

def pathPrimaryCap (v : Nat) (K C ρ : Rat) := K/(v:Rat)*(C+ρ⁻¹)^2

include H pos v0 a0 in
theorem path_primary_cap0 : 0≤pathPrimaryCap v K₁ C ρ := by
  have h : 0≤C+ρ⁻¹ := by have m := H.rate.one; have q := Rat.inv_pos.mpr pos; grind
  exact Rat.mul_nonneg (ratio_nonneg a0 v0) (Rat.pow_nonneg h)

include cost within a0 Laws v0 in
theorem path_primary_weight (y z : Fin v) (i : Fin g) :
    Box (weight Q (aux P) S y z i) (K₁/(v:Rat)) := by
  have v1 := Rat.natCast_pos.mpr v0
  have v2 : 0<(v:Rat)^2 := Rat.pow_pos v1
  have row : 0≤R.newIdealLoad S z y i ∧ R.newIdealLoad S z y i≤(v:Rat)*K₁ := by
    classical
    unfold Expansion.newIdealLoad
    constructor
    · apply sum_nonneg
      intro a _
      split
      · exact (S.law a).joint_nonneg _
      · exact Rat.le_refl
    have h := rat_sum_map_le (D.atGuest i) (fun a=>if R.NewPrimary a then (S.law a).joint (z,y) else 0) (fun _=>K₁) (fun a _=>by
      split
      · exact Laws a z y
      · exact a0)
    rw [rat_sum_const] at h
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.le_trans (guest_job_count cost i) (within i))) a0)
  unfold weight
  split
  · refine ⟨?_,?_⟩
    · have z := Rat.mul_nonneg row.1 (Rat.le_of_lt (Rat.inv_pos.mpr v2))
      have y := ratio_nonneg a0 v0
      simp only [Rat.div_def] at z ⊢
      grind
    · apply Rat.le_of_mul_le_mul_right _ v2
      rw [Rat.div_mul_cancel (Rat.ne_of_gt v2),Rat.pow_succ,Rat.pow_one,←Rat.mul_assoc,
        Rat.div_mul_cancel (Rat.ne_of_gt v1),Rat.mul_comm]
      exact row.2
  · have t := ratio_nonneg a0 v0
    exact ⟨by grind,t⟩

include H supply pos cost within v0 a0 Laws in
theorem path_primary_coeff (y z : Fin v) (i : Fin g) :
    Box (weight Q (aux P) S y z i*BulkGauge.gain B (ports Q I (aux P) y z i))
      (pathPrimaryCap v K₁ C ρ) := by
  have h : 1≤C+ρ⁻¹ := by have m := H.rate.one; have q := Rat.inv_pos.mpr pos; grind
  exact (X.path_primary_weight S Q P cost within v0 a0 Laws y z i).mul
    ((BulkGauge.norm B _ (fun u m=>(X.primary_density Q I P H supply pos y z i u m).2)).weaken
      (Spur.pow_mono h (ports_length Q I (aux P) y z i)))

noncomputable def pathPrimaryColumn (y z : Fin v) :=
  NewPrimaryProbe.column Q B I (aux P) S y z _
    (path_primary_cap0 P H pos v0 a0) (X.path_primary_coeff S Q I P H supply pos cost within v0 a0 Laws y z)

noncomputable def pathPrimaryMenu : List (BulkColumn v g c) :=
  ((Edge.complete v).filter fun f=>decide (f.low∉Q.banned (.inl f.high))).flatMap fun f=>
    [X.pathPrimaryColumn S Q I P H supply pos cost within v0 a0 Laws f.low f.high,
      X.pathPrimaryColumn S Q I P H supply pos cost within v0 a0 Laws f.high f.low]

theorem path_primary_menu_near (f : Edge v) (openPair : f.low∉Q.banned (.inl f.high)) :
    let L := X.pathPrimaryMenu S Q I P H supply pos cost within v0 a0 Laws
    X.pathPrimaryColumn S Q I P H supply pos cost within v0 a0 Laws f.low f.high∈L ∧
      X.pathPrimaryColumn S Q I P H supply pos cost within v0 a0 Laws f.high f.low∈L := by
  have m : f∈(Edge.complete v).filter (fun f=>decide (f.low∉Q.banned (.inl f.high))) := List.mem_filter.mpr ⟨Edge.mem_complete f,decide_eq_true openPair⟩
  exact ⟨List.mem_flatMap.mpr ⟨f,m,by simp⟩,List.mem_flatMap.mpr ⟨f,m,by simp⟩⟩

theorem path_primary_menu_size :
    (X.pathPrimaryMenu S Q I P H supply pos cost within v0 a0 Laws).length≤v^2 := by
  simp only [pathPrimaryMenu,List.length_flatMap,List.length_cons,List.length_nil,DegreeLedger.sum_map_const]
  have a := Nat.mul_le_mul_left 2 (List.length_filter_le
    (fun f : Edge v=>decide (f.low∉Q.banned (.inl f.high))) (Edge.complete v))
  simp only [Edge.length_complete,Edge.twice_capacity,Nat.pow_two] at a ⊢
  exact Nat.le_trans a (Nat.mul_le_mul_left v (Nat.sub_le v 1))

theorem path_primary_menu_eligible (d N W : Nat) (rad : d≤r) (rows : g≤2*v)
    (bound : (2*v:Nat)*pathPrimaryCap v K₁ C ρ≤(N:Rat)) (width : 3≤W) :
    ∀ L∈X.pathPrimaryMenu S Q I P H supply pos cost within v0 a0 Laws,
      L.Calibrated N ∧ L.Far (rosterHome X.hub) d ∧ L.arity+1≤W := by
  intro L mem
  obtain ⟨f,yes,part⟩ := List.mem_flatMap.mp mem
  have okay := of_decide_eq_true (List.mem_filter.mp yes).2
  have yes' (y z : Fin v) (on : y∉Q.banned (.inl z)) :
      let C₀ := X.pathPrimaryColumn S Q I P H supply pos cost within v0 a0 Laws y z
      C₀.Calibrated N ∧ C₀.Far (rosterHome X.hub) d ∧ C₀.arity+1≤W := by
    have far : ¬Within (hubIncidence (rosterHome X.hub)) d (.inl z) (.inl y) :=
      fun h=>on (Q.inside _ _ (radius_widen rad h))
    exact ⟨NewPrimaryProbe.calibrated Q B I (aux P) S y z _ _ _ N rows bound,
      NewPrimaryProbe.ports_far Q I (aux P) y z d rad far,width⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl|rfl
  · exact yes' _ _ okay
  · exact yes' _ _ (fun h=>okay (Q.flip _ _ h))


end BHPT.AtomPrep.AtomDecomposition.Scaffold
