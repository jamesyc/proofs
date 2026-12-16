module
public import ErdosPosa.Routes

@[expose] public section
namespace ErdosPosa

private theorem ball_size_growth_step {V : Type} {G : Graph V} {F W : List V}
    {seeds : Region V} {i p q : Nat} (hF : F.Nodup)
    (hexpand : p*(ballList G F W seeds i).length ≤
      q*((closedNbd G F (ballList G F W seeds i)).length - (ballList G F W seeds i).length))
    (hdel : 2*q*W.length ≤ p*(ballList G F W seeds i).length) :
    (2*q+p)*(ballList G F W seeds i).length ≤ (2*q)*(ballList G F W seeds (i+1)).length := by
  apply robust_step hexpand hdel
  let B := ballList G F W seeds i
  have hbg := closedNbd_order_ge (G := G) hF (ballList_sublist G F W seeds i)
  have hs := ballList_surviving_neighborhood (G := G) (W := W)
    (seeds := seeds) (r := i) hF
  change B.length ≤ (closedNbd G F B).length at hbg
  change (closedNbd G F B).length ≤ (ballList G F W seeds (i+1)).length + W.length at hs
  change B.length + ((closedNbd G F B).length - B.length) ≤ _
  omega

/-- Robust balls in the concrete dyadic optimizer: the radius is
simultaneously linear in the original logarithmic order J and quadratic
in the optimizer logarithmic order. Only the seed volume and the
forbidden list determine the allowed deletion budget. -/
theorem optimizer_large_ball {V : Type} {G : Graph V} {F W : List V}
    {seeds : Region V} {J : Nat}
    (hF : F.Nodup) (ePos : 0 < arcCount G F)
    (hj : 128 ≤ Nat.log2 F.length) (hjJ : Nat.log2 F.length ≤ J)
    (hopt : ∀ U : List V, U.Sublist F → 0 < U.length →
      arcCount G U * (F.length * logarithmicPenalty J F.length) ≤
        arcCount G F * (U.length * logarithmicPenalty J U.length))
    (seedPos : 0 < (ballList G F W seeds 0).length)
    (deleteBudget : localGrowthBlock (Nat.log2 F.length) * W.length ≤
      (ballList G F W seeds 0).length) :
    2^((63*Nat.log2 F.length)/64) <
      (ballList G F W seeds (dyadicGrowthRadius J (Nat.log2 F.length))).length := by
  let j := Nat.log2 F.length
  let size (i : Nat) := (ballList G F W seeds i).length
  have hmono (i : Nat) : size 0 ≤ size i :=
    ballList_length_mono hF (Nat.zero_le i)
  have hpos (i : Nat) : 0 < size i := Nat.lt_of_lt_of_le seedPos (hmono i)
  have hx (i : Nat) (hi : size i ≤ 2^((63*j)/64)) :
      j*size i ≤ (384*J)*((closedNbd G F (ballList G F W seeds i)).length-size i) ∧
      size i ≤ (768*(j+1))*((closedNbd G F (ballList G F W seeds i)).length-size i) :=
    dyadic_optimizer_expands hF (ballList_sublist G F W seeds i) (hpos i) ePos hj hjJ hi hopt
  have hjpos : 0 < j := by change 0 < Nat.log2 F.length; omega
  have hGlobal (hwin : globalGrowthBlock J j ≤ localGrowthBlock j)
      (i : Nat) (_ : i < dyadicGrowthRadius J j) (hbelow : size i ≤ 2^((63*j)/64)) :
      (768*J+j)*size i ≤ (768*J)*size (i+1) := by
    have hdel := dyadic_global_delete hjpos hwin (Nat.le_trans deleteBudget (hmono i))
    have hs : 2*(384*J) = 768*J := by omega
    rw [← hs] at hdel ⊢
    exact ball_size_growth_step hF (hx i hbelow).1 hdel
  have hLocal (_ : localGrowthBlock j ≤ globalGrowthBlock J j)
      (i : Nat) (_ : i < dyadicGrowthRadius J j) (hbelow : size i ≤ 2^((63*j)/64)) :
      (localGrowthBlock j+1)*size i ≤ (localGrowthBlock j)*size (i+1) := by
    have hdel := Nat.le_trans deleteBudget (hmono i)
    have hnum : 2*(768*(j+1)) = localGrowthBlock j := by unfold localGrowthBlock; omega
    change localGrowthBlock j * W.length ≤ size i at hdel
    rw [← hnum] at hdel ⊢
    rw [← Nat.one_mul (size i)] at hdel
    have hp : 1*size i ≤
        (768*(j+1))*((closedNbd G F (ballList G F W seeds i)).length-size i) := by
      rw [Nat.one_mul]
      exact (hx i hbelow).2
    exact ball_size_growth_step hF hp hdel
  obtain ⟨i,hi,hl⟩ := dyadic_growth_exceeds (size := size) (J := J) (j := j)
    hjpos hjJ seedPos hGlobal hLocal
  exact Nat.lt_of_lt_of_le hl (ballList_length_mono hF hi)

end ErdosPosa
