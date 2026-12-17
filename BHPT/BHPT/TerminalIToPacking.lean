module
public import BHPT.TerminalTransferProof

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

def terminalCoefficientCap (c : Rat) : Rat := (c⁻¹)^4

theorem normalized_coefficient_legal (Q : List (Request v g)) (J : TerminalDensities v g)
    (leaf : Request v g→Fin v→Rat) (c κ : Rat) (c0 : 0<c)
    (L : IdealTerminalLaw Q J leaf c κ) (q : Request v g) (y z : Fin v) :
    Box ((terminalCoefficientCap c)⁻¹*J.coefficient q y z) 1 := by
  have m0 : 0<terminalCoefficientCap c := Rat.pow_pos (Rat.inv_pos.mpr c0)
  have h := coefficient_bound J c c0 q y z
    ⟨Rat.le_trans (Rat.le_of_lt c0) (L.jointBounds q y z).1,(L.jointBounds q y z).2⟩
    (L.parentBounds q y).1 (L.physicalBounds y z).1 (L.maskBounds q.2 z).1
  have H : Box (J.coefficient q y z) (terminalCoefficientCap c) := ⟨by have b := h.1; grind, h.2⟩
  have e := (Box.abs_self (terminalCoefficientCap c)⁻¹).mul H
  rwa [Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr m0)),
    Rat.inv_mul_cancel _ (Rat.ne_of_gt m0)] at e

end BHPT.TerminalMoments

namespace BHPT.Leaf

open Binary Coins Nibble TerminalMoments

/-- The S terminal half, starting at actual (I) and (J), ideal density
identities and the sparse-near ledger with genuinely unused allowed
slots. The precision choices precede the host order and consume only
these explicit bulk outputs. The theorem does not assert the output of
the shared atom allocation. -/
theorem finish_from_terminal_tables (c κ : Rat) (c0 : 0<c) (c1 : c≤1) (κ0 : 0<κ) :
    ∃ ε₀ τ₀ : Rat,0<ε₀ ∧ 0<τ₀ ∧ ∃ N₀ : Nat,
      ∀ n, N₀≤hostOrder n→∀ {g : Nat} {F : Family g}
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
  let d := min c (min m (s/2))
  have m0 : 0<m := Rat.mul_pos (Rat.pow_pos c0) (Rat.inv_pos.mpr (by decide))
  have u0 : 0<1+κ := by grind
  have s0 : 0<s := Rat.mul_pos κ0 (Rat.inv_pos.mpr u0)
  have min_pos {x y : Rat} (h : 0<x) (k : 0<y) : 0<min x y := by
    rw [Rat.min_def]
    split
    · exact h
    · exact k
  have d0 : 0<d := min_pos c0 (min_pos m0 (Rat.mul_pos s0 (Rat.inv_pos.mpr (by decide))))
  have dc : d≤c := lower_min_left c _
  have dm : d≤m := Rat.le_trans (lower_min_right c _) (lower_min_left m _)
  have ds : d≤s/2 := Rat.le_trans (lower_min_right c _) (lower_min_right m _)
  have d1 := Rat.le_trans dc c1
  let M := terminalCoefficientCap c
  have M0 : 0<M := Rat.pow_pos (Rat.inv_pos.mpr c0)
  obtain ⟨η₀,ηpos,Nf,finish⟩ := finish_native_binary d d0 d1
  let h := min η₀ s
  have h0 : 0<h := by dsimp only [h]; rw [Rat.min_def]; split <;> assumption
  have hη : h≤η₀ := lower_min_left η₀ s
  have hs : h≤s := lower_min_right η₀ s
  let ε₀ := h/(10*M)
  let τ₀ := h*m/10
  have dM : 0<10*M := Rat.mul_pos (by decide) M0
  have ep0 : 0<ε₀ := Rat.mul_pos h0 (Rat.inv_pos.mpr dM)
  have tp0 : 0<τ₀ := Rat.mul_pos (Rat.mul_pos h0 m0) (Rat.inv_pos.mpr (by decide))
  obtain ⟨Nb,big⟩ := eventual_nat_gt (10/h)
  refine ⟨ε₀,τ₀,ep0,tp0,Nb+Nf,?_⟩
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
    have eq : τ₀=h/10*m := by dsimp [τ₀]; simp only [Rat.div_def]; grind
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
