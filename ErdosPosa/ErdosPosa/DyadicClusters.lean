module
public import ErdosPosa.Clusters
public import ErdosPosa.ExpanderBall
public import ErdosPosa.SizeThreshold
public import ErdosPosa.CliqueWidth
public import ErdosPosa.DenseMinor

@[expose] public section
namespace ErdosPosa

set_option exponentiation.threshold 9000

/-- The concrete numerical hypotheses retained by the large optimizer.
The dyadic block index is k = floor(log₂|F|/64). The radius
continues to use the finer index floor(log₂|F|). -/
structure LargeOptimizer {V : Type} (G : Graph V) (F : List V) (J k : Nat) : Prop where
  nodup : F.Nodup
  nonzero_arcs : 0 < arcCount G F
  index : k = Nat.log2 F.length / 64
  large : 128 ≤ k
  scale : Nat.log2 F.length ≤ J
  optimal : ∀ U : List V, U.Sublist F → 0 < U.length →
    arcCount G U * (F.length * logarithmicPenalty J F.length) ≤
      arcCount G F * (U.length * logarithmicPenalty J U.length)

theorem LargeOptimizer.order_pos {V : Type} {G : Graph V} {F : List V} {J k : Nat}
    (h : LargeOptimizer G F J k) : 0 < F.length := by
  by_cases he : F = []
  · subst F
    have he' := h.nonzero_arcs
    simp [arcCount,graphArcs] at he'
  · exact List.ne_nil_iff_length_pos.mp he

theorem LargeOptimizer.log_lower {V : Type} {G : Graph V} {F : List V} {J k : Nat}
    (h : LargeOptimizer G F J k) : 128 ≤ Nat.log2 F.length := by
  have h₁ := h.index
  have h₂ := h.large
  omega

/-- Build all disjoint clusters at the exact size and radius needed for
the greedy routing argument. The witness is supported in the optimizer. -/
theorem LargeOptimizer.pack_clusters {V : Type} {G : Graph V} {F : List V} {J k : Nat}
    (h : LargeOptimizer G F J k) :
    Nonempty (ClusterPacking G F (2^(25*k)) (dyadicGrowthRadius J (Nat.log2 F.length)) (2^(12*k))) := by
  let j := Nat.log2 F.length
  let R := dyadicGrowthRadius J j
  have hk : k = j/64 := h.index
  have hj₀ : 0 < F.length := h.order_pos
  have hk₀ : 0 < k := by have := h.large; omega
  have hm : 2^(64*k) ≤ F.length := (Nat.le_log2 (by omega)).mp (by omega)
  apply greedy_clusters
  intro W hw
  have hW : W.length ≤ 2^(37*k) := by
    rw [show 37*k=12*k+25*k by omega,Nat.pow_add]
    exact hw
  have hroom := room_for_seed hm hk₀ hW
  have hbudget := cluster_seed_budget h.index h.large hW
  obtain ⟨A,hA,hAsize,hAsafe⟩ := choose_allowed_seeds h.nodup hroom
  have hApos : 0 < A.length := by rw [hAsize]; exact Nat.pow_pos (by decide)
  have hEq := seed_ball_zero_size (G := G) h.nodup hA hAsafe
  have hBeq : 2*(768*(j+1)) = localGrowthBlock j := by unfold localGrowthBlock; omega
  have hB := optimizer_large_ball (G := G) (F := F) (W := W) (seeds := fun v => v ∈ A)
    h.nodup h.nonzero_arcs h.log_lower h.scale h.optimal (by rw [hEq]; exact hApos)
    (by rw [hEq,hAsize]; change localGrowthBlock j * W.length ≤ _; rw [← hBeq]; exact hbudget)
  have hAv : A.length * 2^(25*k) ≤ (ballList G F W (fun v => v ∈ A) R).length := by
    rw [hAsize, ← Nat.pow_add]
    have hl : 38*k+25*k ≤ (63*j)/64 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (Nat.le_of_lt hB)
  obtain ⟨u,hu,hball⟩ := choose_big_center_ball h.nodup (Nat.pow_pos (by decide)) hAv hApos
  exact cluster_from_ball h.nodup (hAsafe u hu).1 (hAsafe u hu).2
    (Nat.pow_pos (by decide)) hball

/-- Each cluster's set of surviving vertices is large enough to grow a
large ball after deleting the entire greedy family of disjoint routes. -/
theorem LargeOptimizer.cluster_ball_after_routes {V : Type} {G : Graph V} {F W : List V}
    {J k : Nat} (h : LargeOptimizer G F J k)
    (C : BoundedCluster G F (2^(25*k)) (dyadicGrowthRadius J (Nat.log2 F.length)))
    (hw : W.length ≤ 2^(24*k)*(2*(dyadicGrowthRadius J (Nat.log2 F.length))+1)) :
    2^(63*k) < (ballList G F W (fun v => v ∈ C.vertices)
      (dyadicGrowthRadius J (Nat.log2 F.length))).length := by
  classical
  let j := Nat.log2 F.length
  let R := dyadicGrowthRadius J j
  let a := (ballList G F W (fun v => v ∈ C.vertices) 0).length
  have hcover : C.vertices ⊆ ballList G F W (fun v => v ∈ C.vertices) 0 ++ W := by
    intro v hv
    by_cases hvw : v ∈ W
    · exact List.mem_append_right _ hvw
    · exact List.mem_append_left _ (mem_ballList.mpr (routeBall_zero.mpr
        ⟨hv,C.subset hv,hvw⟩))
  have hvol := C.nodup.length_le_of_subset hcover
  rw [C.size,List.length_append] at hvol
  change 2^(25*k) ≤ a+W.length at hvol
  have hjpos : 0 < j := Nat.lt_of_lt_of_le (by decide) h.log_lower
  have hR := (dyadicGrowthRadius_bounds hjpos h.scale).2
  have hcap := cluster_route_budget h.index h.large hR hw
  have hcap' : 2*(localGrowthBlock j*W.length) ≤ 2^(25*k) := by
    have he : 2*(localGrowthBlock j*W.length) = 4*(768*(j+1))*W.length := by
      unfold localGrowthBlock
      simp only [← Nat.mul_assoc]
    rw [he]
    exact hcap
  have hsmallW : W.length ≤ localGrowthBlock j*W.length :=
    Nat.le_mul_of_pos_left _ (by unfold localGrowthBlock; omega)
  have hcapA : localGrowthBlock j*W.length ≤ a := by omega
  have hApos : 0 < a := by
    have hs : 0 < 2^(25*k) := Nat.pow_pos (by decide)
    omega
  have hb := optimizer_large_ball h.nodup h.nonzero_arcs h.log_lower h.scale h.optimal hApos hcapA
  have hbexp : 63*k ≤ (63*j)/64 := by
    have hk := h.index
    change k = j/64 at hk
    omega
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hbexp) hb


/-- The common ball mass is large enough to select more than 4r centers. -/
theorem LargeOptimizer.route_mass {V : Type} {G : Graph V} {F : List V} {J k r : Nat}
    (h : LargeOptimizer G F J k) (hr : 0 < r) (hk : 67+Nat.log2 r ≤ 11*k) :
    F.length * (4*r) < (2^(12*k))*(2^(63*k)) := by
  let j := Nat.log2 F.length
  have hind : k = j/64 := h.index
  have hm : F.length < 2^(64*(k+1)) :=
    (Nat.log2_lt (by have hp := h.order_pos; omega)).mp (by omega)
  have hr0 : r < 2^(Nat.log2 r+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have hpow : 2+(Nat.log2 r+1) ≤ 11*k-64 := by omega
  have hfour : 4*r ≤ 2^(11*k-64) := calc
    _ ≤ 4*2^(Nat.log2 r+1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hr0)
    _ = 2^(2+(Nat.log2 r+1)) := by rw [Nat.pow_add 2 2 (Nat.log2 r+1)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hpow
  calc
    _ < 2^(64*(k+1))*(4*r) := Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos (by decide) hr)
    _ ≤ 2^(64*(k+1))*2^(11*k-64) := Nat.mul_le_mul_left _ hfour
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

/-- The whole large case of the small dense treewidth witness. -/
theorem LargeOptimizer.small_width {V : Type} {G : Graph V} {F : List V} {J k r : Nat}
    (h : LargeOptimizer G F J k) (hr : 0 < r) (hk : 67+Nat.log2 r ≤ 11*k) :
    ∃ Y : List V, Y.Sublist F ∧
      Y.length ≤ (4*r+1) + (4*r+1)*(4*r+1)*(4*(dyadicGrowthRadius J (Nat.log2 F.length))+1) ∧
      ¬Nonempty (TreeDecomposition G (fun v => v ∈ Y) r) := by
  let ℓ := 2^(12*k)
  let R := dyadicGrowthRadius J (Nat.log2 F.length)
  obtain ⟨P⟩ := h.pack_clusters
  exact small_width_of_clusters (G := G) (host := F) (w := r) (r := R) (ℓ := ℓ)
    (a := 2^(63*k)) (fun i v => v ∈ (P.cluster i).vertices) h.nodup
    (fun i => (P.cluster i).center) (fun i => (P.cluster i).containsCenter)
    (fun i _ hv => (P.cluster i).subset hv) (fun {_ _ _} hp hq => P.disjoint hp hq)
    (fun i v hv => (P.cluster i).spoke v hv)
    (fun W hW i => Nat.le_of_lt (h.cluster_ball_after_routes (P.cluster i) (by
      change W.length ≤ ℓ*ℓ*(R+R+1) at hW
      have he : ℓ*ℓ = 2^(24*k) := by unfold ℓ; rw [← Nat.pow_add]; congr 1; omega
      rw [he, show R+R+1 = 2*R+1 by omega] at hW
      exact hW)))
    (h.route_mass hr hk)

/-- Absolute polynomial coefficient for the logarithmic witness order. -/
def denseWitnessPolynomial (r : Nat) : Nat :=
  (2^8192 + 100000)*(r+1)^6

theorem denseWitnessPolynomial_eq : ∃ A : Nat,
    ∀ r, denseWitnessPolynomial r = A*(r+1)^6 :=
  ⟨2^8192+100000,fun _ => rfl⟩

/-- Below either threshold the optimizer itself has polynomial order.
The loss from the dyadic block is 64/11 < 6; explicitly
64(k+1) ≤ 66k+64 ≤ 6 log₂r+460 in the second case. -/
private theorem small_optimizer_order {m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (hk : ¬(128 ≤ Nat.log2 m / 64 ∧ 67+Nat.log2 r ≤ 11*(Nat.log2 m / 64))) :
    m ≤ (2^8192)*(r+1)^6 := by
  have hlog : Nat.log2 m+1 ≤ 8192+Nat.log2 r*6 := by omega
  have hsize : m < 2^(Nat.log2 m+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have hrsize : 2^(Nat.log2 r) ≤ r := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  calc
    _ ≤ 2^(Nat.log2 m+1) := Nat.le_of_lt hsize
    _ ≤ 2^(8192+Nat.log2 r*6) := Nat.pow_le_pow_right (by decide) hlog
    _ = 2^8192 * (2^(Nat.log2 r))^6 := by
      rw [Nat.pow_add 2 8192 (Nat.log2 r*6), Nat.pow_mul]
    _ ≤ 2^8192 * (r+1)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem large_optimizer_order_bound {r J R : Nat} (hJ : 0 < J) (hR : R ≤ 1538*J) :
    (4*r+1)+(4*r+1)*(4*r+1)*(4*R+1) ≤ denseWitnessPolynomial r * J := by
  let a := 4*r+1
  have ha : a ≤ a*a*J := by
    have ha0 : 0 < a := by omega
    calc
      a ≤ a*(a*J) := Nat.le_mul_of_pos_right _ (Nat.mul_pos ha0 hJ)
      _ = a*a*J := (Nat.mul_assoc _ _ _).symm
  have hRad : 4*R+1 ≤ 6153*J := by omega
  have hTerm : a*a*(4*R+1) ≤ a*a*(6153*J) := Nat.mul_le_mul_left _ hRad
  have hsum : a+a*a*(4*R+1) ≤ (6154*(a*a))*J := calc
    _ ≤ a*a*J + a*a*(6153*J) := Nat.add_le_add ha hTerm
    _ = a*a*(J + 6153*J) := by rw [Nat.mul_add (a*a) J (6153*J)]
    _ = (6154*(a*a))*J := by
      rw [show J+6153*J = 6154*J by omega]
      ac_rfl
  have hbound : 6154*(a*a) ≤ denseWitnessPolynomial r := calc
    _ ≤ 6154*((4*(r+1))*(4*(r+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = 98464*(r+1)^2 := by
      rw [Nat.pow_two, show 98464 = 6154*4*4 by decide]
      ac_rfl
    _ ≤ 100000*(r+1)^6 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left 100000 (2^8192))
  exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hbound)

/-- Section 2, with every finite and numerical step checked in Lean.
The large case uses a separator argument on routed clusters, so it does
not rely on random sampling of clique minors. -/
theorem small_dense_witness (V : Type) (r : Nat) (hr : 0 < r) :
    SmallDenseWitness V r (denseWitnessPolynomial r) := by
  intro G xs hnd hxn hDense
  obtain ⟨F,hFs,hFn,hFd,hOpt⟩ := logarithmic_density_optimizer G xs hxn hDense
  let j := Nat.log2 F.length
  let k := j/64
  let J := Nat.log2 xs.length+1
  have hJ : 0 < J := by unfold J; omega
  have hjJ : j ≤ J := Nat.le_trans (log2_mono_for_density hFs.length_le) (Nat.le_succ _)
  have hJlog : J ≤ logBudget xs.length := Nat.add_le_add_right
    (log2_mono_for_density (Nat.le_succ xs.length)) 1
  by_cases hlarge : 128 ≤ k ∧ 67+Nat.log2 r ≤ 11*k
  · have hePos : 0 < arcCount G F :=
      Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hr) hFn) hFd
    have h : LargeOptimizer G F J k :=
      ⟨hFs.nodup hnd,hePos,rfl,hlarge.1,hjJ,hOpt⟩
    obtain ⟨Y,hY,hYsize,hno⟩ := h.small_width hr hlarge.2
    have hR := (dyadicGrowthRadius_bounds (Nat.lt_of_lt_of_le (by decide) h.log_lower) hjJ).1
    exact ⟨Y,hY.trans hFs,Nat.le_trans
      (Nat.le_trans hYsize (large_optimizer_order_bound hJ hR))
      (Nat.mul_le_mul_left _ hJlog),hno⟩
  · have hsize := small_optimizer_order hFn hr hlarge
    refine ⟨F,hFs,?_ ,dense_induced_width_witness hr hFn (hFs.nodup hnd) hFd⟩
    calc
      _ ≤ 2^8192*(r+1)^6 := hsize
      _ ≤ denseWitnessPolynomial r := Nat.mul_le_mul_right _ (Nat.le_add_right (2^8192) 100000)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by unfold logBudget; omega)

end ErdosPosa
