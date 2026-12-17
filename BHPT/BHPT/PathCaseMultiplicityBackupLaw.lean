module
public import BHPT.AtomBackupWeights

@[expose] public section

/-! Legal continuation is normalized locally at each real backup step.
At least half of the original row remains; every protected slot price
therefore grows by at most two, regardless of earlier backup choices. -/
namespace BHPT.AtomPrep
open Coins Nibble
variable {v m : Nat}

noncomputable def openBackupRow (G : Hypergraph v m) (B : List (Fin v)) (L : List (Fin m)) : List (Fin m) := by
  classical
  exact L.filter (fun e=>decide (¬forbiddenBackup G B e))

noncomputable def openBackupMass (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) : Rat :=
  ((openBackupRow G B L).map w).sum

theorem open_backup_receipt (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) :
    openBackupMass G B L w+blockedBackupMass G B L w=(L.map w).sum := by
  classical
  rw [openBackupMass,openBackupRow,blockedBackupMass,sum_filter_as_ite]
  simp only [decide_eq_true_eq,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases h : forbiddenBackup G B e <;> simp [h,Rat.zero_add,Rat.add_zero]

theorem open_backup_half (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) (pos : ∀ e∈L,0≤w e)
    (total : (L.map w).sum=1)
    (room : (B.map (backupResourceLoad G L w)).sum≤1/2) :
    1/2≤openBackupMass G B L w := by
  have h := open_backup_receipt G B L w
  rw [total] at h
  have b := Rat.le_trans (blocked_backup_mass_le G B L w pos) room
  grind

noncomputable def openBackupWeight (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) (e : Fin m) : Rat :=
  w e/openBackupMass G B L w

theorem open_backup_legal (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (e : Fin m) (h : e∈openBackupRow G B L) :
    e∈L ∧ ¬forbiddenBackup G B e := by
  classical
  simpa [openBackupRow] using h

theorem open_backup_normalized (G : Hypergraph v m) (B : List (Fin v))
    (L : List (Fin m)) (w : Fin m→Rat) (pos : ∀ e∈L,0≤w e)
    (half : 1/2≤openBackupMass G B L w) :
    let A := openBackupRow G B L
    let p := openBackupWeight G B L w
    (∀ e∈A,0≤p e) ∧ (A.map p).sum=1 ∧
    (∀ r,backupResourceLoad G A p r≤2*backupResourceLoad G L w r) := by
  let A := openBackupRow G B L
  let H := openBackupMass G B L w
  have hp : 0<H := by grind
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr hp)
  have upper : H⁻¹≤2 := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)]
    have z := Rat.mul_le_mul_of_nonneg_left half (by decide : (0:Rat)≤2)
    simpa only [show (2:Rat)*(1/2)=1 by decide +kernel] using z
  refine ⟨fun e he=>Rat.mul_nonneg (pos e (open_backup_legal G B L e he).1) inv,?_,?_⟩
  · change (A.map (fun e=>w e/H)).sum=1
    rw [show (fun e=>w e/H)=(fun e=>H⁻¹*w e) from funext (fun _=>Rat.mul_comm ..),rat_sum_map_scale]
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)
  · intro r
    have hz : 0≤backupResourceLoad G L w r := sum_nonneg L _ (fun e he=>by
      split <;> first | exact pos e he | exact Rat.le_refl)
    have e : backupResourceLoad G A (openBackupWeight G B L w) r=
        H⁻¹*backupResourceLoad G A w r := by
      unfold backupResourceLoad
      rw [←rat_sum_map_scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases b : r∈G.support a <;>
        simp [b,openBackupWeight,H,Rat.div_def,Rat.mul_comm]
    rw [e]
    have comp : backupResourceLoad G A w r≤backupResourceLoad G L w r := by
      classical
      unfold backupResourceLoad
      rw [show A=L.filter (fun e=>decide (¬forbiddenBackup G B e)) from rfl,sum_filter_as_ite]
      apply rat_sum_map_le
      intro e he
      by_cases h : r∈G.support e <;> by_cases q : forbiddenBackup G B e <;>
        simp [h,q,pos e he]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left comp inv) (Rat.mul_le_mul_of_nonneg_right upper hz)

end BHPT.AtomPrep
