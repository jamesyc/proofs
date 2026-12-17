module
public import BHPT.TerminalIToPacking
public import BHPT.BinaryExplicitFinish

@[expose] public section

namespace BHPT.Leaf

open Binary Coins Nibble TerminalMoments

structure TerminalSchedule (c κ : Rat) where
  δ : Rat
  δ0 : 0<δ
  δ1 : δ≤1
  δcap : δ≤c
  δphysical : δ≤c^4/4
  δslot : δ≤(κ/(1+κ))/2

def terminalSchedule (c κ : Rat) (c0 : 0<c) (c1 : c≤1) (κ0 : 0<κ) :
    TerminalSchedule c κ := by
  let m := c^4/4
  let s := κ/(1+κ)
  let d := min c (min m (s/2))
  have m0 : 0<m := Rat.mul_pos (Rat.pow_pos c0) (Rat.inv_pos.mpr (by decide))
  have u0 : 0<1+κ := by grind
  have s0 : 0<s := Rat.mul_pos κ0 (Rat.inv_pos.mpr u0)
  have min_pos {x y : Rat} (h : 0<x) (k : 0<y) : 0<min x y := by
    rw [Rat.min_def]
    split <;> assumption
  have d0 : 0<d := min_pos c0 (min_pos m0 (Rat.mul_pos s0 (Rat.inv_pos.mpr (by decide))))
  have dc : d≤c := lower_min_left c _
  exact ⟨d,d0,Rat.le_trans dc c1,dc,Rat.le_trans (lower_min_right c _) (lower_min_left m _),
    Rat.le_trans (lower_min_right c _) (lower_min_right m _)⟩

def TerminalSchedule.error (T : TerminalSchedule c κ) := (nativeParameters T.δ T.δ0 T.δ1).error
def TerminalSchedule.buffer (T : TerminalSchedule c κ) := min T.error (κ/(1+κ))
def TerminalSchedule.epsilon (T : TerminalSchedule c κ) := T.buffer/(10*terminalCoefficientCap c)
def TerminalSchedule.near (T : TerminalSchedule c κ) := T.buffer*(c^4/4)/10
def TerminalSchedule.cutoff (T : TerminalSchedule c κ) : Nat := natCeil (10/T.buffer)+binaryCutoff T.δ T.δ0 T.δ1

theorem TerminalSchedule.positive (T : TerminalSchedule c κ) (c0 : 0<c) (κ0 : 0<κ) :
    0<T.buffer ∧ 0<T.epsilon ∧ 0<T.near := by
  have pos0 := (nativeParameters T.δ T.δ0 T.δ1).error0
  have p : 0<κ/(1+κ) := Rat.mul_pos κ0 (Rat.inv_pos.mpr (by grind))
  have h : 0<T.buffer := by
    unfold TerminalSchedule.buffer
    rw [Rat.min_def]
    split <;> assumption
  have m : 0<terminalCoefficientCap c := Rat.pow_pos (Rat.inv_pos.mpr c0)
  exact ⟨h,Rat.mul_pos h (Rat.inv_pos.mpr (Rat.mul_pos (by decide) m)),
    Rat.mul_pos (Rat.mul_pos h (Rat.mul_pos (Rat.pow_pos c0) (Rat.inv_pos.mpr (by decide)))) (Rat.inv_pos.mpr (by decide))⟩

/-- The S terminal half, starting at actual (I) and (J), ideal density
identities and the sparse-near ledger with genuinely unused allowed
slots. The precision choices precede the host order and consume only
these explicit bulk outputs. The theorem does not assert the output of
the shared atom allocation. -/
theorem finish_from_terminal_tables_at_cutoff (c κ : Rat) (c0 : 0<c) (c1 : c≤1) (κ0 : 0<κ) :
    let U := terminalSchedule c κ c0 c1 κ0
    let ε₀ := U.epsilon
    let τ₀ := U.near
    ∀ n, U.cutoff≤hostOrder n→∀ {g : Nat} {F : Family g}
      (P : Frames F (hostOrder n)) (R : Graph (hostOrder n))
      (allow : Fin g×Fin (hostOrder n)→Bool) (J : TerminalDensities (hostOrder n) g)
      (leaf : Request (hostOrder n) g→Fin (hostOrder n)→Rat) (ε τ : Rat),
      0≤ε → ε≤ε₀ → 0≤τ → τ≤τ₀ →
      IdealTerminalLaw (requests P) J leaf c κ →
      TerminalFrameCounts R (requests P) allow J c τ →
      TerminalITable R (requests P) allow J (terminalCoefficientCap c) ε →
      Compatible P allow → LeafEdges P → (oldNames P).Nodup →
      (∀ e∈oldNames P,e∉R.edges.map Subtype.val) → Nonempty (Packing n F) := by
  let m := c^4/4
  let s := κ/(1+κ)
  let U := terminalSchedule c κ c0 c1 κ0
  let d := U.δ
  have m0 : 0<m := Rat.mul_pos (Rat.pow_pos c0) (Rat.inv_pos.mpr (by decide))
  have u0 : 0<1+κ := by grind
  have d0 : 0<d := U.δ0
  have dc : d≤c := U.δcap
  have dm : d≤m := U.δphysical
  have ds : d≤s/2 := U.δslot
  have d1 : d≤1 := U.δ1
  let M := terminalCoefficientCap c
  have M0 : 0<M := Rat.pow_pos (Rat.inv_pos.mpr c0)
  let η₀ := U.error
  have ηpos : 0<η₀ := (nativeParameters U.δ U.δ0 U.δ1).error0
  let Nf := binaryCutoff d d0 d1
  have finish := finish_native_binary_at_cutoff d d0 d1
  let h := U.buffer
  have h0 : 0<h := (U.positive c0 κ0).1
  have hη : h≤η₀ := lower_min_left η₀ s
  have hs : h≤s := lower_min_right η₀ s
  let ε₀ := U.epsilon
  let τ₀ := U.near
  have dM : 0<10*M := Rat.mul_pos (by decide) M0
  let Nb := natCeil (10/h)
  have big := nat_ceiling_cutoff (10/h) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr h0)))
  dsimp only
  intro n hn g F P R allow J leaf ε τ ε0 εb τ0 τb L T I compatible le oldND disjoint
  let N := hostOrder n
  have hn' : Nb+Nf≤N := hn
  have ep : M*ε≤h/10 := by
    have b := Rat.mul_le_mul_of_nonneg_right εb (Rat.le_of_lt dM)
    have e : ε₀*(10*M)=h := Rat.div_mul_cancel (Rat.ne_of_gt dM)
    rw [e] at b
    have q := Rat.div_mul_cancel (a := h) (by decide : (10:Rat)≠0)
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<10)
    rw [q]
    grind
  have near : τ/m≤h/10 := by
    apply Rat.le_of_mul_le_mul_right _ m0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt m0)]
    have eq : τ₀=h/10*m := by dsimp only [τ₀,TerminalSchedule.near,m,h]; simp only [Rat.div_def]; grind
    rwa [←eq]
  have vp : 0<(N:Rat) := Rat.natCast_pos.mpr (by dsimp [N,hostOrder]; omega)
  have large := big N (by omega)
  have one : (N:Rat)⁻¹≤h/10 := by
    have hineq := div_le_of_denominator (by decide : (0:Rat)≤1)
      (Rat.mul_pos (by decide : (0:Rat)<10) (Rat.inv_pos.mpr h0)) large
    have eq : 1/(10/h)=h/10 := by simp only [Rat.div_def,Rat.inv_mul_rev,Rat.inv_inv,Rat.one_mul,Rat.mul_comm]
    change (1:Rat)/(N:Rat)≤1/(10/h) at hineq
    rw [eq] at hineq
    simpa only [Rat.div_def,Rat.one_mul] using hineq
  have s1 : 1/(1+κ)=1-s := by
    have a := Rat.inv_mul_cancel (1+κ) (Rat.ne_of_gt u0)
    dsimp [s]
    simp only [Rat.div_def,Rat.one_mul]
    grind
  have modp : s/2+s/2=s := by grind
  have test := native_of_terminal_tables L c0 c1 κ0 M0 ε0 T I d η₀ d0 dc dm (Rat.le_of_lt ηpos)
    (by change M*ε+τ/m≤η₀; grind) (by change 2*M*ε+(N:Rat)⁻¹≤η₀; grind)
    (by change 1/(1+κ)+M*ε+τ/m≤1-d; grind)
  exact finish n (by change Nf≤N; omega) P R allow
    (terminalNative (requests P) allow J) η₀ (Rat.le_of_lt ηpos) Rat.le_refl test
      compatible le oldND disjoint

end BHPT.Leaf
