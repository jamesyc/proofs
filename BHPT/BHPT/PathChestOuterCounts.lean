module
public import BHPT.PathChestOuterSelected

@[expose] public section

/-! A deterministic census for the D bills. Only two anchor measurements
are needed beyond the word tests already required for F: the old x/free y
count, and the adjacent old-plus-new count within each row. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

structure Observation (o a χ z : Rat) : Prop where
  old : ∀ x y, G.Adj x y → Near (oldRows D x y:Rat) o a
  hits : ∀ i x, D.free i x=true → Near (neighbors D i x) χ z

private theorem together {u v c d r s : Rat} (U : Near u c r) (V' : Near v d s) :
    Near (u+v) (c+d) (r+s) := by
  obtain ⟨h,k⟩ := U
  obtain ⟨p,q⟩ := V'
  exact ⟨by grind only,by grind only⟩

private theorem total {α : Type} (A : List α) (g : α→Rat) {c z : Rat}
    (each : ∀ i∈A, Near (g i) c z) :
    Near (A.map g).sum ((A.length:Rat)*c) ((A.length:Rat)*z) := by
  induction A with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul]
    exact Near.refl 0
  | cons i A ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,
      Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
    rw [Rat.add_comm _ c,Rat.add_comm _ z]
    exact together (each i (by simp)) (ih fun x hx => each x (List.mem_cons_of_mem _ hx))

variable {before : Role → Rat} {o a χ z f r : Rat}

theorem pin_count (live : Live L G) (x0 : before .x=f) (y0 : before .y=f)
    (rows : actualRows L D.pending (freeWalls D) before r)
    (obs : Observation D o a χ z) {x y : V} (adj : G.Adj x y) :
    Near (pinRows D x y) (o+f*before .z*(j:Rat)) (a+r) := by
  unfold pinRows
  rw [D.anchor_free_rows]
  exact together (obs.old _ _ adj) (picked_rows D live x0 y0 rows adj)

theorem both_count (live : Live L G) (x0 : before .x=f) (y0 : before .y=f)
    (rows : actualRows L D.pending (freeWalls D) before r)
    (obs : Observation D o a χ z) (χ0 : 0≤χ) (z0 : 0≤z)
    (e : Edge (hostOrder b)) (he : e∈G.edges)
    (u : V) (hu : e.low=u ∨ e.high=u) :
    Near (bothRows D e.low e.high u) (χ*(f*f*(j:Rat))) ((j:Rat)*z+χ*r) := by
  let A := group D e.low e.high
  have ready (i) (h : i∈A) : Near (neighbors D i u) χ z := by
    obtain ⟨l,k⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2
    apply obs.hits
    rcases hu with rfl|rfl
    · exact l
    · exact k
  have size : A.length≤j := by
    simpa only [A,group,List.length_finRange] using
      (List.length_filter_le (fun i => D.free i e.low && D.free i e.high) (List.finRange j))
  have h := total A (fun i => neighbors D i u) ready
  rw [Rat.mul_comm _ χ] at h
  have lim := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) z0
  exact (h.grow lim).combine ((joint_free D live x0 y0 rows e he).scale χ0)

end BHPT.PathCase.StageG.Arm
