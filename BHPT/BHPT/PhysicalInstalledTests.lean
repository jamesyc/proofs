module
public import BHPT.PhysicalTerminalColumns
public import BHPT.SolPinAlarmBudget
public import BHPT.SolWeightedTerminalRegistry

@[expose] public section

/-! Bound both ordered pin screens using one fixed temperature,
without an n-dependent accuracy hypothesis on the roster. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble FamilyAnchorState AtomDecomposition Binary Expansion

private theorem pin_log_meter {v D z : Nat} (wide : v.log2.log2+1≤z) (room : D+1≤2^z) :
    dyadicOrder v 3 * dyadicOrder v 3 * (D+1) ≤ 2^(9*z) := by
  have log : v.log2+1≤2^z := Nat.le_trans Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) wide)
  have six : 6≤2^(3*z) := Nat.le_trans (by decide : 6≤2^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h : dyadicOrder v 3 ≤ 2^(4*z) := by
    rw [show 4*z=3*z+z by omega,Nat.pow_add]
    exact Nat.mul_le_mul six log
  have t := Nat.mul_le_mul (Nat.mul_le_mul h h) room
  rwa [←Nat.pow_add,←Nat.pow_add,show 4*z+4*z+z=9*z by omega] at t

private theorem paid_temperature {A x V : Rat} (h : 128*A≤x*x*V)
    (x0 : 0<x) (x1 : x≤1) (v0 : 0<V) {N D : Rat}
    (small : N≤A) (cost : A=N*N*D) :
    N/(x*V)*4≤1/2 ∧ 32*(N/(x*V))*(N/(x*V))*(D*(2*V))≤1/2 := by
  have W := Rat.mul_pos x0 v0
  have h₁ := Rat.mul_le_mul_of_nonneg_left x1 (Rat.le_of_lt W)
  have h₂ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt v0)
  have e := Rat.div_mul_cancel (a:=N) (Rat.ne_of_gt W)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ W
    grind only
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos W W)
  have eq : 32*(N/(x*V))*(N/(x*V))*(D*(2*V))*(x*V*(x*V)) = 64*A*V := by
    rw [cost,show 32*(N/(x*V))*(N/(x*V))*(D*(2*V))*(x*V*(x*V)) =
      64*((N/(x*V))*(x*V))*((N/(x*V))*(x*V))*D*V by grind only,e]
    grind only
  rw [eq]
  grind only

def pinReadCutoff (H j : Nat) (τ : Rat) := bulkGuardCutoff (9*H) j 32 (τ*τ)

theorem one_temperature {v D H j count : Nat} {τ : Rat} (v0 : 0<v) (τ0 : 0<τ) (τ1 : τ≤1)
    (wide : v.log2.log2+1≤H*(v.log2.log2+1)^j)
    (room : D+1≤2^(H*(v.log2.log2+1)^j))
    (items : count≤(D+1)*(2*v)) (big : pinReadCutoff H j τ≤v) :
    let q := dyadicScale v 3 (τ*(v:Rat)) (Rat.mul_pos τ0 (Rat.natCast_pos.mpr v0))
    q.scale*4≤1/2 ∧ 32*q.scale*q.scale*(count:Rat)≤1/2 := by
  intro q
  have z := pin_log_meter wide room
  rw [←Nat.mul_assoc] at z
  let M := dyadicOrder v 3
  let A := M*M*(D+1)
  have h := bulk_guard_from_cutoff (9*H) j 32 (τ*τ) (by decide) (Rat.mul_pos τ0 τ0) v big A z
  have h' := Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (Rat.le_of_lt (Rat.mul_pos τ0 τ0))
  have size : 128*(A:Rat)≤τ*τ*(v:Rat) := by grind only
  have m0 : 0<M := by unfold M dyadicOrder;exact Nat.mul_pos (by decide) (by omega)
  have mv : M≤A := Nat.le_trans (Nat.le_mul_of_pos_right _ m0) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have id : (A:Rat)=(M:Rat)*(M:Rat)*((D+1:Nat):Rat) := by rw [show A=M*M*(D+1) from rfl,Rat.natCast_mul,Rat.natCast_mul]
  obtain ⟨jump,burn⟩ := paid_temperature size τ0 τ1 (Rat.natCast_pos.mpr v0)
    (Rat.natCast_le_natCast.mpr mv) id
  have n := Rat.natCast_le_natCast.mpr items
  rw [Rat.natCast_mul,Rat.natCast_mul 2,Rat.natCast_ofNat] at n
  exact ⟨jump,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left n
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) q.scale0) q.scale0)) burn⟩

theorem weighted_test_count {v g : Nat} (guests : g≤2*v) (v6 : 6≤v) :
    2*(v*v+g*v)≤v^3 := by
  have h := Nat.mul_le_mul_right v guests
  rw [Nat.mul_assoc] at h
  have h' := Nat.mul_le_mul_right (v*v) v6
  rw [show v^3=v*(v*v) by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]]
  omega

variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (keep : BulkKeep v g) (slots : Fin g×Fin v→Bool) (G : Graph v)

noncomputable def installedTests : BulkSeed.Tests R v :=
   fun y=>J.terminalCensus C keep y ++ T.weightedTerminalCensus a0 a1 slots G y

local notation "tests" => S.installedTests crop X T a0 a1 keep slots G
theorem installed_tests_count {exp : Nat} (start : 3≤exp) (v6 : 6≤v) (few : g≤2*v) :
    (∀ y,(tests y).length+1≤v^exp) ∧
    (∀ y,(fun _ _=>1)∈tests y) ∧
    (∀ y,J.terminalCensus C keep y⊆tests y) ∧
    (∀ y,T.weightedTerminalCensus a0 a1 slots G y⊆tests y) := by
  refine ⟨?_,fun y=>List.mem_append_left _ (J.terminal_census_plain C keep y),
    fun _ _ m=>List.mem_append_left _ m,fun _ _ m=>List.mem_append_right _ m⟩
  intro y
  have w := T.weighted_terminal_census_count a0 a1 slots G y
  have h := J.terminal_census_count C keep (by omega) y
  rw [Nat.pow_two] at h
  rw [installedTests,List.length_append]
  exact Nat.le_trans (by omega) (Nat.le_trans (weighted_test_count few v6)
    (Nat.pow_le_pow_right (by omega) start))

end BHPT.AtomPrep.Decomp.Stage
