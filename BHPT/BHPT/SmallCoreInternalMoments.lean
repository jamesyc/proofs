module
public import BHPT.SmallCoreInternalReserve

@[expose] public section

/-! Deterministic finite sampling without replacement. This is used
for the non-tiny internal orientation: every ordered distinct guest
word contributes its original leaf weight to every compatible tip. -/
namespace BHPT.SmallCore.BlockEligibility.Internal.Moments
open SafePairs
variable {α β : Type}

theorem row_append (L R : List α) (w : α→Rat) :
    rowMass (L++R) w=rowMass L w+rowMass R w := by
  simp only [rowMass,List.map_append,List.sum_append]

theorem row_flatMap (L : List α) (f : α→List β) (w : β→Rat) :
    rowMass (L.flatMap f) w=rowMass L (fun a => rowMass (f a) w) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons,row_append,ih]
    rfl

def cut [DecidableEq α] (L : List α) (a : α) : List α :=
  L.filter (fun x => decide (x≠a))

theorem in_cut [DecidableEq α] (L : List α) (a x : α) :
    x∈cut L a↔x∈L ∧ x≠a := by simp [cut]

theorem cut_mass [DecidableEq α] (L : List α) (nd : L.Nodup) (w : α→Rat) (a : α) (loc : a∈L) :
    rowMass (cut L a) w=rowMass L w-w a := by
  let yes := fun x : α => decide (x≠a)
  have h := rowMass_partition L yes w
  change rowMass L w=rowMass (cut L a) w+rowMass (L.filter (fun x => !yes x)) w at h
  have eq : (L.filter (fun x => !yes x)).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
    intro x
    by_cases e : x=a
    · subst x; simp [yes,loc]
    · simp [yes,e]
  rw [rowMass_perm eq] at h
  change rowMass L w=rowMass (cut L a) w+(w a+0) at h
  grind

def words [DecidableEq α] (L : List α) : Nat→List (List α)
  | 0 => [[]]
  | k+1 => L.flatMap (fun x => (words (cut L x) k).map (fun D => x::D))

theorem word_spec [DecidableEq α] (L : List α) (k : Nat) (D : List α) (on : D∈words L k) :
    D.length=k ∧ D.Nodup ∧ D⊆L := by
  induction k generalizing L D with
  | zero =>
    have h := List.mem_singleton.mp on
    subst D
    simp
  | succ k ih =>
    have on' : D∈L.flatMap (fun a => (words (cut L a) k).map (fun d => a::d)) := on
    obtain ⟨a,am,rest⟩ := List.mem_flatMap.mp on'
    obtain ⟨K,km,rfl⟩ := List.mem_map.mp rest
    have h := ih (cut L a) K km
    refine ⟨by simp [h.1],List.nodup_cons.mpr ⟨?_,h.2.1⟩,?_⟩
    · intro has
      exact ((in_cut L a a).mp (h.2.2 has)).2 rfl
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact am
      · exact ((in_cut L a z).mp (h.2.2 rest)).1

def product (w : α→Rat) (D : List α) : Rat := (D.map w).prod

def moment [DecidableEq α] (L : List α) (w : α→Rat) (k : Nat) : Rat :=
  rowMass (words L k) (product w)

theorem moment_step [DecidableEq α] (L : List α) (w : α→Rat) (k : Nat) :
    moment L w (k+1)=rowMass L (fun a => w a*moment (cut L a) w k) := by
  unfold moment
  rw [words,row_flatMap]
  apply rowMass_congr
  intro a _
  rw [rowMass_map,←rowMass_scale]
  rfl

theorem moment_zero [DecidableEq α] (L : List α) (w : α→Rat) : moment L w 0=1 := by
  simp [moment,words,rowMass,product,Rat.add_zero]

theorem product0 (L : List α) (w : α→Rat) (q : ∀ a∈L,0≤w a) : 0≤product w L := by
  induction L with
  | nil => change 0≤(1:Rat); decide
  | cons a L ih =>
    exact Rat.mul_nonneg (q a List.mem_cons_self) (ih (fun x h => q x (List.mem_cons_of_mem _ h)))

theorem mass0 (L : List α) (w : α→Rat) (g : ∀ a∈L,0≤w a) : 0≤rowMass L w := by
  have n := rowMass_le L (fun _ => 0) w g
  rwa [rowMass_const,Rat.zero_mul] at n

theorem moment_upper [DecidableEq α] (L : List α) (nd : L.Nodup) (w : α→Rat)
    (w0 : ∀ x∈L,0≤w x) (μ : Rat) (μ0 : 0≤μ) (total : rowMass L w≤μ) (k : Nat) :
    moment L w k≤μ^k := by
  induction k generalizing L with
  | zero => rw [moment_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [moment_step]
    have le := rowMass_le L (fun a => w a*moment (cut L a) w k) (fun a => w a*μ^k) (fun a hit => by
      apply Rat.mul_le_mul_of_nonneg_left _ (w0 a hit)
      apply ih (cut L a) (nd.filter _) (fun x hx => w0 x ((in_cut L a x).mp hx).1)
      rw [cut_mass L nd w a hit]
      have p := w0 a hit
      grind)
    have eq : (fun a => w a*μ^k)=(fun a => μ^k*w a) := funext fun _ => Rat.mul_comm _ _
    rw [eq,rowMass_scale] at le
    rw [Rat.pow_succ]
    have l := Rat.mul_le_mul_of_nonneg_left total (Rat.pow_nonneg μ0 (n:=k))
    grind

theorem moment_lower [DecidableEq α] (L : List α) (nd : L.Nodup) (w : α→Rat)
    (cap μ : Rat) (c0 : 0≤cap) (μ0 : 0≤μ)
    (ω : ∀ x∈L,0≤w x ∧ w x≤cap) (k : Nat) (more : μ+(k:Rat)*cap≤rowMass L w) :
    μ^k≤moment L w k := by
  induction k generalizing L with
  | zero => rw [moment_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [moment_step]
    have le := rowMass_le L (fun a => w a*μ^k) (fun a => w a*moment (cut L a) w k) (fun a hit => by
      apply Rat.mul_le_mul_of_nonneg_left _ (ω a hit).1
      apply ih (cut L a) (nd.filter _) (fun x hx => ω x ((in_cut L a x).mp hx).1)
      rw [cut_mass L nd w a hit]
      have p := (ω a hit).2
      have bridge : ((k+1:Nat):Rat)=(k:Rat)+1 := by push_cast; rfl
      rw [bridge] at more
      grind)
    have eq : (fun a => w a*μ^k)=(fun a => μ^k*w a) := funext fun _ => Rat.mul_comm _ _
    rw [eq,rowMass_scale] at le
    rw [Rat.pow_succ]
    have non := Rat.mul_nonneg (Rat.natCast_nonneg (a:=k+1)) c0
    have m : μ≤rowMass L w := by grind
    have l := Rat.mul_le_mul_of_nonneg_left m (Rat.pow_nonneg μ0 (n:=k))
    grind

theorem cut_filter [DecidableEq α] (L : List α) (f : α→Bool) (x : α) :
    cut (L.filter f) x=(cut L x).filter f := by
  unfold cut
  simp only [List.filter_filter,Bool.and_comm]

/-- Imposing a mask on the guests is exactly an indicator on their
ordered word. This identity makes the full mask intersection bound
apply to the historical list without any fresh random input. -/
theorem filtered_moment [DecidableEq α] (L : List α) (f : α→Bool) (w : α→Rat) (k : Nat) :
    moment (L.filter f) w k=
      rowMass (words L k) (fun D => if D.all f then product w D else 0) := by
  induction k generalizing L with
  | zero => simp [moment,words,rowMass]
  | succ k ih =>
    rw [moment_step,rowMass_filter,words,row_flatMap]
    apply rowMass_congr
    intro a _
    rw [rowMass_map]
    cases h : f a
    · simp only [h,Bool.false_eq_true,ite_false,List.all_cons,Bool.false_and,rowMass_const,Rat.zero_mul]
    · simp only [h,ite_true,List.all_cons,Bool.true_and]
      rw [cut_filter,ih]
      rw [←rowMass_scale]
      apply rowMass_congr
      intro D _
      change w a*(if D.all f then product w D else 0)=(if D.all f then w a*product w D else 0)
      split <;> simp [Rat.mul_zero]

theorem sum_over_tips [DecidableEq α] (L : List α) (Y : List β) (w : α→Rat) (k : Nat)
    (f : α→β→Bool) (C : Rat) (w0 : ∀ x∈L,0≤w x)
    (inter : ∀ D : List α,D.Nodup→D.length=k→D⊆L→
      ((Y.filter (fun y => D.all (fun a => f a y))).length:Rat)≤C) :
    rowMass Y (fun y => moment (L.filter (fun a => f a y)) w k)≤C*moment L w k := by
  have shape (y : β) := filtered_moment L (fun a => f a y) w k
  rw [rowMass_congr _ _ _ (fun y _ => shape y),MaskGram.rowMass_swap]
  have b := rowMass_le (words L k)
    (fun D => rowMass Y (fun y => if D.all (fun a => f a y) then product w D else 0))
    (fun D => C*product w D) (fun D yes => by
    have e := word_spec L k D yes
    have n := product0 D w (fun x h => w0 x (e.2.2 h))
    have c := Rat.mul_le_mul_of_nonneg_left (inter D e.2.1 e.1 e.2.2) n
    have h : rowMass Y (fun y => if D.all (fun a => f a y) then product w D else 0)=
        product w D*((Y.filter (fun y => D.all (fun a => f a y))).length:Rat) := by
      rw [←rowMass_filter,rowMass_const]
    rw [h]
    exact Rat.le_trans c (by rw [Rat.mul_comm]; exact Rat.le_refl))
  rwa [rowMass_scale] at b

end BHPT.SmallCore.BlockEligibility.Internal.Moments
