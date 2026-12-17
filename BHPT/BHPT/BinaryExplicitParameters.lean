module
public import BHPT.BinaryCalibrate

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble

/-- A closed Nat bound for a real-size rational floor. -/
theorem nat_ceiling_cutoff (a : Rat) (a0 : 0≤a) :
    ∀ N≥natCeil a,a≤(N:Rat) := by
  intro N h
  exact Rat.le_trans (natCeil_between a a0).1 (Rat.natCast_le_natCast.mpr h)

def binarySwitchCutoff (s : Rat) : Nat := natCeil (2/(s*s))

theorem choose_flip_budget_at_cutoff (s α β : Rat) (s0 : 0<s) (s1 : s≤1/10) (αs : α≤s*s) (βs : 8*s≤β) :
    ∀ N≥binarySwitchCutoff s,Nonempty (FlipBudget N s α β) := by
  have p := Rat.mul_pos s0 s0
  intro N hN
  have h := nat_ceiling_cutoff (2/(s*s)) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr p))) N hN
  have eq := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt p)
  have bound := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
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

theorem choose_end_budget_at_cutoff (s δ ε W : Rat) (s0 : 0<s) (s1 : s≤1/10)
    (deficitCond : δ+ε≤s*s) (wit : 10*s+ε≤W) :
    ∀ N≥binarySwitchCutoff s,Nonempty (EndBudget N s δ ε W) := by
  have p := Rat.mul_pos s0 s0
  intro N hN
  have h := nat_ceiling_cutoff (2/(s*s)) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr p))) N hN
  have eq := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt p)
  have bound := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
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

def nativeParameters (d : Rat) (d0 : 0<d) (d1 : d≤1) :
    NativeParameters d := by
  let P := twoPathFloor d
  let W := rawWitnessFloor d
  let M := weightCap d
  let s := W/100
  let Δ := s*s/4
  let ζ := W/2
  let D := 100*(M+1)
  let u := min (s*s/D) (P/100)
  let ε := min (u*u/100) (s*s/100)
  have P0 : 0<P := twoPathFloor_pos d0
  have W0 : 0<W := rawWitnessFloor_pos d0
  have W1 : W≤1 := rawWitnessFloor_le_one d0 d1
  have M0 : 0<M := weightCap_pos d0
  have inv100 : 0<(100:Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
  have s0 : 0<s := Rat.mul_pos W0 inv100
  have ss : 0<s*s := Rat.mul_pos s0 s0
  have s1 : s≤1/10 := by
    have b := Rat.div_mul_cancel (a := W) (by decide : (100:Rat)≠0)
    change s*100=W at b
    grind
  have posD : 0<D := Rat.mul_pos (by decide) (by dsimp [M]; grind)
  have u0 : 0<u := by
    unfold u
    rw [Rat.min_def]
    split
    · exact Rat.mul_pos ss (Rat.inv_pos.mpr posD)
    · exact Rat.mul_pos P0 inv100
  have ε0 : 0<ε := by
    unfold ε
    rw [Rat.min_def]
    split
    · exact Rat.mul_pos (Rat.mul_pos u0 u0) inv100
    · exact Rat.mul_pos ss inv100
  have Δ0 : 0≤Δ := Rat.le_of_lt (Rat.mul_pos ss (Rat.inv_pos.mpr (by decide)))
  have ζ0 : 0≤ζ := Rat.le_of_lt (Rat.mul_pos W0 (Rat.inv_pos.mpr (by decide)))
  have us := lower_min_left (s*s/D) (P/100)
  have up := lower_min_right (s*s/D) (P/100)
  have εu := lower_min_left (u*u/100) (s*s/100)
  have εs := lower_min_right (u*u/100) (s*s/100)
  have U := Rat.mul_le_mul_of_nonneg_right us (Rat.le_of_lt posD)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt posD)] at U
  change u*D≤s*s at U
  have p100 := Rat.mul_le_mul_of_nonneg_right up (by decide : (0:Rat)≤100)
  rw [Rat.div_mul_cancel (by decide : (100:Rat)≠0)] at p100
  change u*100≤P at p100
  have ss' := Rat.mul_le_mul_of_nonneg_right s1 (Rat.le_of_lt s0)
  have um0 := Rat.mul_nonneg (Rat.le_of_lt u0) (Rat.le_of_lt M0)
  have eq1 : 100*s=W := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by decide : (100:Rat)≠0)
  have epss := Rat.mul_le_mul_of_nonneg_right εs (by decide : (0:Rat)≤100)
  rw [Rat.div_mul_cancel (by decide : (100:Rat)≠0)] at epss
  change ε*100≤s*s at epss
  have epsu := Rat.mul_le_mul_of_nonneg_right εu (by decide : (0:Rat)≤100)
  rw [Rat.div_mul_cancel (by decide : (100:Rat)≠0)] at epsu
  change ε*100≤u*u at epsu
  have Δeq : Δ*4=s*s := Rat.div_mul_cancel (by decide)
  have ζeq : ζ*2=W := Rat.div_mul_cancel (by decide)
  have uq : u≤1/10 := by dsimp [D] at U; grind
  have y := Rat.mul_le_mul_of_nonneg_right uq (Rat.le_of_lt u0)
  refine ⟨u,s,ε,Δ,ζ,u0,uq,s0,s1,ε0,by grind,Δ0,by grind,ζ0,?_,?_,?_,?_,?_,?_⟩
  · grind
  · grind
  · dsimp [D] at U
    grind
  · dsimp [D] at U
    grind
  · grind
  · have q : ζ/2*2=ζ := Rat.div_mul_cancel (by decide)
    grind

end BHPT.TerminalMoments
