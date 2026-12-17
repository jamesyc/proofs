module
public import BHPT.SmallCoreCutCount

@[expose] public section

/-! Rational, deterministic balanced-expansion reserve theorem of
Capacity-cuts §1. Every inequality is about the actual finite edge-copy
roster. Handling the integer midpoint directly lets the small-cut term
use the full expansion margin minus two degree errors. -/
namespace BHPT.SmallCore.BipartiteCopies

variable {m p : Nat} (G : BipartiteCopies m m p)

def DegreeBand (t e : Rat) : Prop :=
  (∀ x, t-e ≤ (G.leftDegree x : Rat) ∧ (G.leftDegree x : Rat)≤t+e) ∧
  (∀ y, t-e ≤ (G.rightDegree y : Rat) ∧ (G.rightDegree y : Rat)≤t+e)

def BalancedExpansion (j : Rat) : Prop :=
  ∀ X Y, X.Nodup → Y.Nodup → X.length=Y.length → X.length≤m/2 →
    j*(X.length:Rat)≤((G.crossing X Y).length:Rat)

private theorem left_deficit (t e : Rat) (band : G.DegreeBand t e)
    {X Y : List (Fin m)} (xn : X.Nodup) (yn : Y.Nodup) (size : Y.length≤X.length) :
    t*((X.length-Y.length:Nat):Rat) - e*((X.length+Y.length:Nat):Rat)
      ≤ ((G.crossing X Y).length:Rat) := by
  have hd₁ := (cast_mass_interval X G.leftDegree (t-e) (t+e)
    (fun x _ => band.1 x)).1
  have hd₂ := (cast_mass_interval Y G.rightDegree (t-e) (t+e)
    (fun y _ => band.2 y)).2
  have r := G.row_partition X Y xn
  have c := G.col_partition X Y yn
  rw [G.between_crossing X Y] at r
  have bridge : mass X G.leftDegree ≤ mass Y G.rightDegree+(G.crossing X Y).length := by
    omega
  have b : (mass X G.leftDegree:Rat) ≤
      ((mass Y G.rightDegree+(G.crossing X Y).length:Nat):Rat) :=
    Rat.natCast_le_natCast.mpr bridge
  have s : ((X.length-Y.length+Y.length:Nat):Rat)=(X.length:Rat) := by
    rw [Nat.sub_add_cancel size]
  rw [Rat.natCast_add] at b s ⊢
  have diff : (X.length:Rat)*(t-e)-(Y.length:Rat)*(t+e)≤
      ((G.crossing X Y).length:Rat) := by grind
  have eq : (X.length:Rat)*(t-e)-(Y.length:Rat)*(t+e) =
      t*((X.length-Y.length:Nat):Rat)-e*((X.length:Rat)+(Y.length:Rat)) := by
    rw [← s]
    grind
  rwa [eq] at diff

private theorem right_deficit (t e : Rat) (band : G.DegreeBand t e)
    {X Y : List (Fin m)} (xn : X.Nodup) (yn : Y.Nodup) (size : Y.length≤X.length) :
    t*((X.length-Y.length:Nat):Rat) -
        e*(((complement X).length+(complement Y).length:Nat):Rat)
      ≤ ((G.crossing X Y).length:Rat) := by
  let XB := complement X
  let YB := complement Y
  have hd₁ := (cast_mass_interval YB G.rightDegree (t-e) (t+e)
    (fun y _ => band.2 y)).1
  have hd₂ := (cast_mass_interval XB G.leftDegree (t-e) (t+e)
    (fun x _ => band.1 x)).2
  have r : (G.between XB YB).length + (G.between XB (complement YB)).length =
      mass XB G.leftDegree := G.row_partition XB YB (complement_nodup _)
  have c : (G.between X YB).length + (G.between XB YB).length = mass YB G.rightDegree :=
    G.col_partition X YB (complement_nodup _)
  have fwd : (G.between X YB).length=(G.crossing X Y).length := congrArg List.length (G.between_crossing X Y)
  rw [fwd] at c
  have bridge : mass YB G.rightDegree ≤ mass XB G.leftDegree+(G.crossing X Y).length := by
    omega
  have b : (mass YB G.rightDegree:Rat) ≤
      ((mass XB G.leftDegree+(G.crossing X Y).length:Nat):Rat) :=
    Rat.natCast_le_natCast.mpr bridge
  have x := complement_length X xn
  have y := complement_length Y yn
  have diff : (X.length-Y.length)+XB.length=YB.length := by
    change X.length+(complement X).length=m at x
    change Y.length+(complement Y).length=m at y
    change (X.length-Y.length)+(complement X).length=(complement Y).length
    omega
  have ds := congrArg (fun z : Nat => (z:Rat)) diff
  rw [Rat.natCast_add] at b ds
  change t*((X.length-Y.length:Nat):Rat) -
    e*((XB.length+YB.length:Nat):Rat) ≤ _
  rw [Rat.natCast_add]
  have diff : (YB.length:Rat)*(t-e)-(XB.length:Rat)*(t+e)≤
      ((G.crossing X Y).length:Rat) := by grind
  have eq : (YB.length:Rat)*(t-e)-(XB.length:Rat)*(t+e) =
      t*((X.length-Y.length:Nat):Rat)-e*((XB.length:Rat)+(YB.length:Rat)) := by
    rw [← ds]
    grind
  rwa [eq] at diff

private theorem reverse_balanced (t e j : Rat) (band : G.DegreeBand t e)
    (expand : G.BalancedExpansion j) (X Y : List (Fin m))
    (xn : X.Nodup) (yn : Y.Nodup) (same : X.length=Y.length) (half : X.length≤m/2) :
    (j-2*e)*(X.length:Rat) ≤ ((G.between (complement X) Y).length:Rat) := by
  have a := expand X Y xn yn same half
  have l := (cast_mass_interval X G.leftDegree (t-e) (t+e)
    (fun x _ => band.1 x)).2
  have r := (cast_mass_interval Y G.rightDegree (t-e) (t+e)
    (fun y _ => band.2 y)).1
  have rows := G.row_partition X Y xn
  have cols := G.col_partition X Y yn
  rw [G.between_crossing X Y] at rows
  have identity : (G.between (complement X) Y).length+mass X G.leftDegree =
      (G.crossing X Y).length+mass Y G.rightDegree := by omega
  have casted := congrArg (fun i : Nat => (i:Rat)) identity
  rw [Rat.natCast_add,Rat.natCast_add] at casted
  rw [← same] at r
  grind

private theorem relax_baseline {t e : Rat} (e0 : 0≤e) {d s h c : Nat}
    (cost : s≤4*h) (baseline : t*(d:Rat) - e*(s:Rat) ≤ (c:Rat)) :
    t*(d:Rat) - 4*e*(h:Rat) ≤ (c:Rat) := by
  have ratio := Rat.natCast_le_natCast.mpr cost
  rw [Rat.natCast_mul] at ratio
  have aa := Rat.mul_le_mul_of_nonneg_left ratio e0
  grind

private theorem scalar_cut (t e j z : Rat) (k d h c : Nat)
    (kt : (k:Rat)≤t) (large : 4*e≤(t-(k:Rat))*z)
    (small : (k:Rat)*z≤j-2*e)
    (baseline : t*(d:Rat)-4*e*(h:Rat)≤(c:Rat))
    (expansion : (j-2*e)*(h:Rat)≤(c:Rat)) : k*d≤c := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  by_cases hD : z*(h:Rat)≤(d:Rat)
  · have ra := Rat.mul_le_mul_of_nonneg_right large (Rat.natCast_nonneg (a := h))
    have nonneg := (Rat.le_iff_sub_nonneg _ _).mp kt
    have rb := Rat.mul_le_mul_of_nonneg_left hD nonneg
    grind
  · have ra := Rat.mul_le_mul_of_nonneg_right small (Rat.natCast_nonneg (a := h))
    have rb := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp hD))
      (Rat.natCast_nonneg (a := k))
    grind

/-- Balanced expansion and the degree interval imply every original
regular-factor cut. There is no division by a cut size, and the odd
midpoint is handled by the same finite complement formula. -/
theorem expanding_cut (m2 : 2≤m) (t e j z : Rat) (k : Nat)
    (e0 : 0≤e) (kt : (k:Rat)≤t) (large : 4*e≤(t-(k:Rat))*z)
    (small : (k:Rat)*z≤j-2*e)
    (band : G.DegreeBand t e) (expand : G.BalancedExpansion j)
    (X Y : List (Fin m)) (xn : X.Nodup) (yn : Y.Nodup) :
    k*(X.length-Y.length)≤(G.crossing X Y).length := by
  by_cases empty : X.length≤Y.length
  · simp [Nat.sub_eq_zero_of_le empty]
  have yLe : Y.length≤X.length := by omega
  let h := m/2
  have xSize := complement_length X xn
  have ySize := complement_length Y yn
  have xLe : X.length≤m := by omega
  have yLeM : Y.length≤m := by omega
  have allX : X⊆List.finRange m := fun x _ => List.mem_finRange x
  have allY : Y⊆List.finRange m := fun x _ => List.mem_finRange x
  by_cases halfX : X.length≤h
  · have cost : X.length+Y.length≤4*X.length := by omega
    have base := relax_baseline e0 cost (G.left_deficit t e band xn yn yLe)
    obtain ⟨Y',nd,inc,_,same⟩ := enlarge_labels yn (List.nodup_finRange m) allY X.length yLe (by simpa only [List.length_finRange] using xLe)
    have eq : X.length=Y'.length := same.symm
    have bal := expand X Y' xn nd eq halfX
    have csub : complement Y'⊆complement Y := fun x hx =>
      (mem_complement _ _).mpr (fun hy => (mem_complement _ _).mp hx (inc hy))
    have count := G.between_mono (A := X) (X := X) (fun _ hx => hx) csub
    rw [G.between_crossing X Y',G.between_crossing X Y] at count
    have grow : (j-2*e)*(X.length:Rat)≤((G.crossing X Y).length:Rat) := by
      have mass := Rat.natCast_le_natCast.mpr count
      have epos := Rat.mul_nonneg e0 (Rat.natCast_nonneg (a := X.length))
      grind
    exact scalar_cut t e j z k (X.length-Y.length) X.length
      (G.crossing X Y).length kt large small base grow
  by_cases halfY : (complement Y).length≤h
  · let YB := complement Y
    let XB := complement X
    have xbLe : XB.length≤YB.length := by
      change X.length+XB.length=m at xSize
      change Y.length+YB.length=m at ySize
      omega
    have ybLe : YB.length≤m := by
      change Y.length+YB.length=m at ySize
      omega
    have cost : XB.length+YB.length≤4*YB.length := by omega
    have base := relax_baseline e0 cost (G.right_deficit t e band xn yn yLe)
    obtain ⟨AX,andup,inc,_,same⟩ := enlarge_labels (complement_nodup X)
      (List.nodup_finRange m) (fun x _ => List.mem_finRange x) YB.length xbLe (by simpa only [List.length_finRange] using ybLe)
    have bal := G.reverse_balanced t e j band expand AX YB andup
      (complement_nodup _) same (by rw [same]; exact halfY)
    rw [same] at bal
    have sub : complement AX ⊆ X := by
      intro x hx
      exact Classical.byContradiction (fun n => (mem_complement _ _).mp hx
        (inc ((mem_complement _ _).mpr n)))
    have subY : YB⊆complement Y := fun _ hx => hx
    have count := G.between_mono sub subY
    change (G.between (complement AX) YB).length ≤ (G.between X (complement Y)).length at count
    rw [G.between_crossing X Y] at count
    have grow := Rat.le_trans bal (Rat.natCast_le_natCast.mpr count)
    exact scalar_cut t e j z k (X.length-Y.length) YB.length
      (G.crossing X Y).length kt large small base grow
  · have yFloor : Y.length≤h := by dsimp [h] at *; omega
    have xAbove : h≤X.length := by omega
    have midLe : h≤m := by dsimp [h]; omega
    have midBound : m≤4*h := by dsimp [h]; omega
    have base : t*((X.length-Y.length:Nat):Rat) - 4*e*(h:Rat)≤
        ((G.crossing X Y).length:Rat) := by
      by_cases near : X.length+Y.length≤m
      · exact relax_baseline e0 (Nat.le_trans near midBound)
          (G.left_deficit t e band xn yn yLe)
      · have hc : (complement X).length+(complement Y).length≤m := by omega
        exact relax_baseline e0 (Nat.le_trans hc midBound)
          (G.right_deficit t e band xn yn yLe)
    obtain ⟨X',xnd,_,xsub,xlen⟩ := enlarge_labels (by simp : ([]:List (Fin m)).Nodup) xn
      (by simp) h (by simp) xAbove
    obtain ⟨Y',ynd,ysub,_,ylen⟩ :=
      enlarge_labels yn (List.nodup_finRange m) allY h yFloor (by simpa only [List.length_finRange] using midLe)
    have bal := expand X' Y' xnd ynd (xlen.trans ylen.symm) (by rw [xlen]; exact Nat.le_refl _)
    rw [xlen] at bal
    have csub : complement Y'⊆complement Y := fun x hx =>
      (mem_complement _ _).mpr (fun hy => (mem_complement _ _).mp hx (ysub hy))
    have count := G.between_mono xsub csub
    rw [G.between_crossing X' Y',G.between_crossing X Y] at count
    have grow : (j-2*e)*(h:Rat)≤((G.crossing X Y).length:Rat) := by
      have mass := Rat.natCast_le_natCast.mpr count
      have epos := Rat.mul_nonneg e0 (Rat.natCast_nonneg (a := h))
      grind
    exact scalar_cut t e j z k (X.length-Y.length) h
      (G.crossing X Y).length kt large small base grow

theorem expanding_factor (m2 : 2≤m) (t e j z : Rat) (k : Nat)
    (e0 : 0≤e) (kt : (k:Rat)≤t) (large : 4*e≤(t-(k:Rat))*z)
    (small : (k:Rat)*z≤j-2*e)
    (band : G.DegreeBand t e) (expand : G.BalancedExpansion j) :
    Nonempty (G.Factor (fun _ => k) (fun _ => k)) :=
  G.regular_factor k (fun X Y xn yn =>
    G.expanding_cut m2 t e j z k e0 kt large small band expand X Y xn yn)

structure Reserve (k : Nat) where
  factor : G.Factor (fun _ => k) (fun _ => k)
  layers : (G.restrict factor.copies).Layers k

/-- The relative parameters of Capacity-cuts §1 are enough for the
actual reserve. The rule works with odd block order and zero target
degree, and uses no simplicity or unproved flow/exact-matching lemma. -/
theorem paper_reserve (m2 : 2≤m) (t δ α d z : Rat) (k : Nat)
    (t0 : 0≤t) (d1 : d≤1) (δ0 : 0≤δ) (α0 : 0≤α) (z0 : 0≤z)
    (target : (k:Rat)≤d*t)
    (large : 4*δ≤(1-d)*z) (small : d*z≤2*α/3-2*δ)
    (band : G.DegreeBand t (δ*t)) (expand : G.BalancedExpansion (α*t)) :
    Nonempty (G.Reserve k) := by
  have td := Rat.mul_le_mul_of_nonneg_right d1 t0
  have kt : (k:Rat)≤t := by grind
  have largeBase := Rat.mul_le_mul_of_nonneg_right large t0
  have extra : (1-d)*t≤t-(k:Rat) := by grind
  have bonus := Rat.mul_le_mul_of_nonneg_right extra z0
  have HL : 4*(δ*t)≤(t-(k:Rat))*z := by grind
  have smallBase := Rat.mul_le_mul_of_nonneg_right small t0
  have scaled := Rat.mul_le_mul_of_nonneg_right target z0
  have HS : (k:Rat)*z≤α*t-2*(δ*t) := by
    have h := Rat.mul_nonneg α0 t0
    grind
  obtain ⟨F⟩ := G.expanding_factor m2 t (δ*t) (α*t) z k
    (Rat.mul_nonneg δ0 t0) kt HL HS band expand
  obtain ⟨L⟩ := (G.restrict F.copies).regular_layers k
    (fun x => by rw [restrict_left]; exact F.leftExact x)
    (fun y => by rw [restrict_right]; exact F.rightExact y)
  exact ⟨⟨F,L⟩⟩

end BHPT.SmallCore.BipartiteCopies
