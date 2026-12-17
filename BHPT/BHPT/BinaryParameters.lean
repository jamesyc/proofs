module
public import BHPT.BinaryExposureControls

@[expose] public section

namespace BHPT.TerminalMoments

open Nibble Coins

def natCeil (x : Rat) : Nat := x.ceil.toNat

theorem natCeil_between (x : Rat) (x0 : 0≤x) : x≤(natCeil x:Rat) ∧ (natCeil x:Rat)<x+1 := by
  have z := Rat.le_ceil (x := x)
  have u := Rat.ceil_lt (x := x)
  have c0 : (0:Int)≤x.ceil := Rat.intCast_le_intCast.mp (by grind)
  have eq : (natCeil x:Rat)=(x.ceil:Rat) := by
    rw [←Rat.intCast_natCast,natCeil,Int.toNat_of_nonneg c0]
  rw [eq]
  exact ⟨z,u⟩

theorem eventual_nat_gt (r : Rat) : ∃ n₀ : Nat,∀ n≥n₀,r≤(n:Rat) := by
  obtain ⟨n₀,h⟩ := eventually_bin r
  exact ⟨n₀,fun n hn => Rat.le_trans (h n hn).2 (Rat.natCast_le_natCast.mpr (Nat.log2_le_self n))⟩

theorem natCeil_positive (x : Rat) (x0 : 0<x) : 0<natCeil x := by
  exact Rat.natCast_pos.mp (by
    have h := (natCeil_between x (Rat.le_of_lt x0)).1
    grind)

structure FlipBudget (N : Nat) (s α β : Rat) where
  H : Nat
  F : Nat
  S : Nat
  disc : α*(N:Rat)≤(H:Rat)
  choose : N*H<F*(S+1)
  supply : ((2*H+4*F+S:Nat):Rat)<β*(N:Rat)
  touched : ((H+2*F:Nat):Rat)≤4*s*(N:Rat)

theorem choose_flip_budget (s α β : Rat) (s0 : 0<s) (s1 : s≤1/10) (αs : α≤s*s) (βs : 8*s≤β) :
    ∃ N₀ : Nat,∀ N≥N₀,Nonempty (FlipBudget N s α β) := by
  have p := Rat.mul_pos s0 s0
  obtain ⟨n₀,h⟩ := eventual_nat_gt (2/(s*s))
  refine ⟨n₀,?_⟩
  intro N hN
  have eq := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt p)
  have bound := Rat.mul_le_mul_of_nonneg_right (h N hN) (Rat.le_of_lt p)
  have b : 2≤s*s*(N:Rat) := by grind
  have N0 : 0≤(N:Rat) := Rat.natCast_nonneg
  have Np : 0<(N:Rat) := Rat.natCast_pos.mpr (by
    by_cases q : N=0
    · subst N; simp only [Rat.natCast_ofNat,Rat.mul_zero] at b; grind
    · omega)
  let H := natCeil (s*s*(N:Rat))
  let F := natCeil (s*(N:Rat))
  let S := natCeil (3*s*(N:Rat))
  have hh := natCeil_between (s*s*(N:Rat)) (Rat.mul_nonneg (Rat.le_of_lt p) N0)
  have ff := natCeil_between (s*(N:Rat)) (Rat.mul_nonneg (Rat.le_of_lt s0) N0)
  have ss := natCeil_between (3*s*(N:Rat)) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.le_of_lt s0)) N0)
  have a := Rat.mul_le_mul_of_nonneg_right αs N0
  refine ⟨⟨H,F,S,Rat.le_trans a hh.1,?_,?_,?_⟩⟩
  · have left : (H:Rat)≤2*s*s*(N:Rat) := by grind
    have right : 3*s*(N:Rat)≤(S:Rat)+1 := by
      have ss' : 3*s*(N:Rat)≤(S:Rat) := ss.1
      grind
    have l := Rat.mul_le_mul_of_nonneg_left left N0
    have r := rat_mul_le_pair ff.1 right
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.le_of_lt s0)) N0)
      (Rat.natCast_nonneg (a := F))
    have positive := Rat.mul_pos (Rat.mul_pos p Np) Np
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  · have sq := Rat.mul_le_mul_of_nonneg_right s1 (Rat.le_of_lt s0)
    have s2 := Rat.mul_le_mul_of_nonneg_right sq N0
    have hi := Rat.mul_le_mul_of_nonneg_right βs N0
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · have sq := Rat.mul_le_mul_of_nonneg_right s1 (Rat.le_of_lt s0)
    have s2 := Rat.mul_le_mul_of_nonneg_right sq N0
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind

structure EndBudget (N : Nat) (s δ ε W : Rat) where
  H : Nat
  U : Nat
  pos : 0<U
  deficit : δ*(N:Rat)+ε*(N:Rat)≤(H:Rat)
  plenty : ((3*H+2*U+2*(2*(N*H)/U):Nat):Rat)+ε*(N:Rat)<W*(N:Rat)

theorem choose_end_budget (s δ ε W : Rat) (s0 : 0<s) (s1 : s≤1/10)
    (deficitCond : δ+ε≤s*s) (wit : 10*s+ε≤W) :
    ∃ N₀ : Nat,∀ N≥N₀,Nonempty (EndBudget N s δ ε W) := by
  have p := Rat.mul_pos s0 s0
  obtain ⟨n₀,h⟩ := eventual_nat_gt (2/(s*s))
  refine ⟨n₀,?_⟩
  intro N hN
  have eq := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt p)
  have bound := Rat.mul_le_mul_of_nonneg_right (h N hN) (Rat.le_of_lt p)
  have b : 2≤s*s*(N:Rat) := by grind
  have N0 : 0≤(N:Rat) := Rat.natCast_nonneg
  have Np : 0<(N:Rat) := Rat.natCast_pos.mpr (by
    by_cases q : N=0
    · subst N; simp only [Rat.natCast_ofNat,Rat.mul_zero] at b; grind
    · omega)
  let H := natCeil (s*s*(N:Rat))
  let U := natCeil (s*(N:Rat))
  have HH : s*s*(N:Rat)≤(H:Rat) ∧ (H:Rat)<s*s*(N:Rat)+1 :=
    natCeil_between _ (Rat.mul_nonneg (Rat.le_of_lt p) N0)
  have UU : s*(N:Rat)≤(U:Rat) ∧ (U:Rat)<s*(N:Rat)+1 :=
    natCeil_between _ (Rat.mul_nonneg (Rat.le_of_lt s0) N0)
  have U0 : 0<(U:Rat) := Rat.natCast_pos.mpr (natCeil_positive _ (Rat.mul_pos s0 Np))
  have debit := Rat.mul_le_mul_of_nonneg_right deficitCond N0
  refine ⟨⟨H,U,Rat.natCast_pos.mp U0,?_,?_⟩⟩
  · exact Rat.le_trans (by grind : _≤s*s*(N:Rat)) HH.1
  · let q := 2*(N*H)/U
    have ql : (q:Rat)*(U:Rat)≤2*(N:Rat)*(H:Rat) := by
      have q' := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (2*(N*H)) U)
      simpa only [q,Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc] using q'
    have Ulower := Rat.mul_le_mul_of_nonneg_left UU.1 (Rat.natCast_nonneg (a := q))
    have hi : (H:Rat)≤(3:Rat)/2*s*s*(N:Rat) := by grind
    have qmid := Rat.mul_le_mul_of_nonneg_left hi
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) N0)
    have cap : (q:Rat)≤3*s*(N:Rat) := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos s0 Np)
      grind
    have sq := Rat.mul_le_mul_of_nonneg_right s1 (Rat.le_of_lt s0)
    have s2 := Rat.mul_le_mul_of_nonneg_right sq N0
    have w := Rat.mul_le_mul_of_nonneg_right wit N0
    have positive := Rat.mul_pos s0 Np
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    change 3*(H:Rat)+2*(U:Rat)+2*(q:Rat)+ε*(N:Rat)<W*(N:Rat)
    grind

end BHPT.TerminalMoments
