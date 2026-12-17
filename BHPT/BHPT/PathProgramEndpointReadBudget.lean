module
public import BHPT.PathProgramActualEndpointP3
public import BHPT.PathCaseCSweep
public import BHPT.PathProgramQuota

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot CPanel Engine
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "V" => (N:Rat)
local notation "Meter" => (A.markMeter B T)

theorem endpoint_named_mass_cap (J : List (Fin g)) (ask : A.rows.Asked J) :
    V*(J.map (Meter).beta).sum≤3*V := by
  have l : J.length≤A.rows.rows.length := by
    have a : A.rows.rows.length=A.rows.first.length+A.rows.second.length+A.rows.third.length := by
      simp only [Groups.rows,List.length_append]
    rcases ask with rfl|rfl|rfl|rfl <;> omega
  have size : (J.length:Rat)≤V := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (A.keep.2.1 ▸ l) (Nat.div_le_self _ _))
  rw [←rat_sum_map_scale]
  have h := rat_sum_map_le J (fun i=>V*(Meter).beta i) (fun _=>3) (by
    intro i _
    rw [A.endpoint_rate B T i]
    have vp : 0<V := Rat.natCast_pos.mpr (Nat.succ_pos _)
    apply Rat.le_of_mul_le_mul_right _ vp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt vp)]
    have b := (Meter).high i
    change (((2*(A.C i).count:Nat):Rat))≤3*V at b
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using b)
  rw [rat_sum_const,Rat.mul_comm] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left size (by decide))

theorem endpoint_column_room {z : Rat} {r q : Nat} {a₀ f m : Rat}
    (z0 : 0≤z) (rsmall : (r:Rat)≤4*z*V) (rank : q≤2)
    (gs : f≤z*V) (a0 : 0≤a₀) (aa : a₀≤z) (hi : m≤3*V) :
    ((q*r:Nat):Rat)+f+2*m*a₀≤128*z*V := by
  have qa : (q:Rat)≤2 := Rat.natCast_le_natCast.mpr rank
  have h := Rat.mul_le_mul_of_nonneg_right qa (Rat.natCast_nonneg (a:=r))
  have p := Rat.mul_le_mul_of_nonneg_left rsmall (by decide : (0:Rat)≤2)
  have s := Rat.mul_le_mul_of_nonneg_right hi a0
  have t := Rat.mul_le_mul_of_nonneg_left aa (Rat.mul_nonneg
    (by decide : (0:Rat)≤3) (Rat.natCast_nonneg (a:=N)))
  rw [Rat.natCast_mul]
  have nonneg := Rat.mul_nonneg z0 (Rat.natCast_nonneg (a:=N))
  grind only

theorem endpoint_row_room {z : Rat} {r : Nat} {a₀ f : Rat}
    (z0 : 0≤z) (rsmall : (r:Rat)≤4*z*V)
    (gs : f≤z*V) (aa : a₀≤z) (host : 3≤z*V) :
    (r:Rat)+f+3+6*a₀*V≤128*z*V := by
  have s := Rat.mul_le_mul_of_nonneg_right aa (Rat.natCast_nonneg (a:=N))
  have t := Rat.mul_le_mul_of_nonneg_left s (by decide : (0:Rat)≤6)
  have nonneg := Rat.mul_nonneg z0 (Rat.natCast_nonneg (a:=N))
  grind only

theorem endpoint_restrict_edits {J : List (Fin g)} (ask : A.rows.Asked J) (f g' : Fin g→Bool) :
    edits J f g'≤edits (List.finRange g) f g' :=
  CPrecharge.Work.countP_sub J (List.finRange g) _ (Groups.asked_unique ask) (fun _ _=>List.mem_finRange _)

end BHPT.AtomPrep.Parity.PathOpening
