module
public import BHPT.SmallCoreTinyTape

@[expose] public section

/-! The stock side of the tiny proof is a deterministic projection
of the actual task chronology. All positive-prefix estimates use a
subsequence of this exact stock, not an independence hypothesis. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide TinyMeans
open Chronology (Ledger Task)
variable {F : Family b} {p r : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
  {kind : Task F p r→ChoiceKind} {weight : Fin b→Rat}
  {positive : ∀ x,0<weight x} {price : Ledger F r→Task F p r→Fin b→Rat}

def siteMasked (P : SampleFactorial.PoolLayout b p) (x : Fin b) (t : SampleFactorial.Site b p) : Rat :=
  if P.allows t.guest t.pool x then t.weight else 0

def siteBad (P : SampleFactorial.PoolLayout b p) (x : Fin b) (flag : Fin p→Fin b→Bool)
    (t : SampleFactorial.Site b p) : Rat :=
  if flag (P.poolOf x) t.guest then 0 else siteMasked P x t

def siteDouble (P : SampleFactorial.PoolLayout b p) (x y : Fin b) (t : SampleFactorial.Site b p) : Rat :=
  if P.mask t.guest y then siteMasked P x t else 0

theorem site_masked0 (P : SampleFactorial.PoolLayout b p) (x : Fin b) (t : SampleFactorial.Site b p) :
    0≤siteMasked P x t := by unfold siteMasked; split <;> first | exact t.weight0 | decide

theorem site_bad0 (P : SampleFactorial.PoolLayout b p) (x : Fin b) (flag : Fin p→Fin b→Bool)
    (t : SampleFactorial.Site b p) : 0≤siteBad P x flag t := by
  unfold siteBad
  split <;> first | exact site_masked0 _ _ _ | decide

theorem site_double0 (P : SampleFactorial.PoolLayout b p) (x y : Fin b)
    (t : SampleFactorial.Site b p) : 0≤siteDouble P x y t := by
  unfold siteDouble
  split <;> first | exact site_masked0 _ _ _ | decide

theorem masked_eval (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (V : Visits P mode kind weight positive price) :
    (make x y flag).masked V=siteMasked P x V.base.task.read/poolMass (P:=P) x := by
  unfold Reads.masked siteMasked
  change (if P.allows V.base.task.read.guest V.base.task.read.pool x then
      V.base.task.read.weight/poolMass (P:=P) x else 0)=_
  split <;> simp [Rat.div_def,Rat.zero_mul]

theorem bad_eval (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (V : Visits P mode kind weight positive price) :
    (make x y flag).bad V=siteBad P x flag V.base.task.read/poolMass (P:=P) x := by
  unfold Reads.bad siteBad
  change (if flag (P.poolOf x) V.base.task.read.guest then 0 else (make x y flag).masked V)=_
  rw [masked_eval]
  split <;> simp [Rat.div_def,Rat.zero_mul]

theorem joint_eval (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (V : Visits P mode kind weight positive price) :
    (make x y flag).double V=siteDouble P x y V.base.task.read/poolMass (P:=P) x := by
  unfold Reads.double siteDouble
  change (if P.mask V.base.task.read.guest y then (make x y flag).masked V else 0)=_
  rw [masked_eval]
  split <;> simp [Rat.div_def,Rat.zero_mul]

theorem regrouped_single (P : SampleFactorial.PoolLayout b p)
    (A : Fin 4→List (SampleFactorial.Site b p)) (x : Fin b)
    (cap : ∀ g i,SampleFactorial.siteMass (A g) i (P.poolOf x)≤2) (g : Fin 4) :
    rowMass (A g) (siteMasked P x)=columnWeight (groupedBook A (P.poolOf x) cap) P.mask g x := by
  rw [grouped_column]
  apply rowMass_congr
  intro t _
  unfold siteMasked SampleFactorial.PoolLayout.allows
  by_cases e : t.pool=P.poolOf x
  · simp [e]
  · have n : P.poolOf x≠t.pool := fun rev => e rev.symm
    simp [e,n]

theorem regrouped_double (P : SampleFactorial.PoolLayout b p)
    (A : Fin 4→List (SampleFactorial.Site b p)) (x y : Fin b)
    (cap : ∀ g i,SampleFactorial.siteMass (A g) i (P.poolOf x)≤2) (g : Fin 4) :
    rowMass (A g) (siteDouble P x y)=columnJoint (groupedBook A (P.poolOf x) cap) P.mask g x y := by
  rw [grouped_joint]
  apply rowMass_congr
  intro t _
  unfold siteDouble siteMasked SampleFactorial.PoolLayout.allows
  by_cases e : t.pool=P.poolOf x
  · cases h : P.mask t.guest y <;> simp_all
  · have n : P.poolOf x≠t.pool := fun rev => e rev.symm
    simp [e,n]

theorem regrouped_bad (P : SampleFactorial.PoolLayout b p)
    (A : List (SampleFactorial.Site b p)) (x : Fin b) (flag : Fin p→Fin b→Bool)
    (u : Rat) (cap : ∀ i,SampleFactorial.siteMass A i (P.poolOf x)≤u) (u0 : 0≤u) :
    rowMass A (siteBad P x flag)≤u*(((List.finRange b).filter (fun i => !flag (P.poolOf x) i)).length:Rat) := by
  have g := grouped_bad A (P.poolOf x) (fun i => !flag (P.poolOf x) i) (fun i => P.mask i x) cap u0
  have eq : rowMass A (siteBad P x flag)=
      rowMass A (fun t => if t.pool=P.poolOf x ∧ (!flag (P.poolOf x) t.guest)=true ∧
        P.mask t.guest x=true then t.weight else 0) := by
    apply rowMass_congr
    intro t _
    unfold siteBad siteMasked SampleFactorial.PoolLayout.allows
    by_cases e : t.pool=P.poolOf x
    · cases h : flag (P.poolOf x) t.guest <;> simp_all
    · have n : P.poolOf x≠t.pool := fun rev => e rev.symm
      simp [e,n]
  rw [eq]
  exact g

variable {a : Fin b} {stop : Ledger F r→Bool}
  {S : Ledger F r} {T : List (Task F p r)} {Q : Weighted.Run b T.length}
  (D : Walk P mode a stop (choosePolicy P mode kind weight positive price) S T Q)

theorem entered_projection_upper (tr : List (Fin b)) (live : Q.Reached tr)
    (x : Fin b) (f : SampleFactorial.Site b p→Rat) (f0 : ∀ t,0≤f t) :
    rowMass (D.entered tr) (fun V => f V.base.task.read/poolMass (P:=P) x)≤
      rowMass (T.map Task.read) f/poolMass (P:=P) x := by
  let q := poolMass (P:=P) x
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (poolMass_pos (P:=P) x))
  have base := D.entered_task_upper tr live (fun t => f t.read) (fun t _ => f0 t.read)
  have e := Rat.mul_le_mul_of_nonneg_left base inv
  rw [←rowMass_map T Task.read] at e
  simp only [←rowMass_scale] at e
  have swap (z : Rat) : q⁻¹*z=z/q := by rw [Rat.div_def,Rat.mul_comm]
  change rowMass _ _≤rowMass (T.map Task.read) f/q
  rw [←swap (rowMass (T.map Task.read) f),←rowMass_scale]
  have eq : rowMass (D.entered tr) (fun v => f v.base.task.read/q)=
      rowMass (D.entered tr) (fun v => q⁻¹*f v.base.task.read) :=
    rowMass_congr _ _ _ (fun v _ => (swap (f v.base.task.read)).symm)
  rw [eq]
  exact e

theorem entered_projection_exact (tr : List (Fin b)) (live : Q.Reached tr)
    (safe : stop (D.realized tr)=false) (x : Fin b) (f : SampleFactorial.Site b p→Rat) :
    rowMass (D.entered tr) (fun V => f V.base.task.read/poolMass (P:=P) x)=
      rowMass (T.map Task.read) f/poolMass (P:=P) x := by
  let q := poolMass (P:=P) x
  have w (t : Task F p r) : f t.read/q=q⁻¹*f t.read := by rw [Rat.div_def,Rat.mul_comm]
  rw [D.entered_task_exact tr live safe (fun t => f t.read/q),
    rowMass_congr _ _ _ (fun t _ => w t),rowMass_scale,rowMass_map,Rat.div_def,Rat.mul_comm]

theorem prefix_masked (tr : List (Fin b)) (live : Q.Reached tr)
    (x y : Fin b) (flag : Fin p→Fin b→Bool) :
    rowMass (D.entered tr) (make x y flag).masked≤
      rowMass (T.map Task.read) (siteMasked P x)/poolMass (P:=P) x := by
  rw [rowMass_congr _ _ _ (fun V _ => masked_eval x y flag V)]
  exact entered_projection_upper D tr live x _ (site_masked0 P x)

theorem exact_masked (tr : List (Fin b)) (live : Q.Reached tr) (safe : stop (D.realized tr)=false)
    (x y : Fin b) (flag : Fin p→Fin b→Bool) :
    rowMass (D.entered tr) (make x y flag).masked=
      rowMass (T.map Task.read) (siteMasked P x)/poolMass (P:=P) x := by
  rw [rowMass_congr _ _ _ (fun V _ => masked_eval x y flag V)]
  exact entered_projection_exact D tr live safe x _

theorem prefix_bad (tr : List (Fin b)) (live : Q.Reached tr)
    (x y : Fin b) (flag : Fin p→Fin b→Bool) :
    rowMass (D.entered tr) (make x y flag).bad≤
      rowMass (T.map Task.read) (siteBad P x flag)/poolMass (P:=P) x := by
  rw [rowMass_congr _ _ _ (fun V _ => bad_eval x y flag V)]
  exact entered_projection_upper D tr live x _ (site_bad0 P x flag)

theorem prefix_joint (tr : List (Fin b)) (live : Q.Reached tr)
    (x y : Fin b) (flag : Fin p→Fin b→Bool) :
    rowMass (D.entered tr) (make x y flag).double≤
      rowMass (T.map Task.read) (siteDouble P x y)/poolMass (P:=P) x := by
  rw [rowMass_congr _ _ _ (fun V _ => joint_eval x y flag V)]
  exact entered_projection_upper D tr live x _ (site_double0 P x y)

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
