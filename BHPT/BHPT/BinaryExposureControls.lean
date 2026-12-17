module
public import BHPT.BinaryLayoutAddresses
public import BHPT.WitnessConcentration
public import BHPT.InfluenceCauchy

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

/-- Uniform normalized width and integrated square budget for one
terminal exposure test. Concentration is then applied to the same
orientation/reservation sample for every certified test. -/
structure ExposureBound (L : List α) (p : α→Rat) [DecidableEq α] (q A : Rat)
    (f : (α→Bool)→Rat) where
  width : α→Rat
  each : ∀ a∈L,HasWidth f a (width a) ∧ width a≤A*q
  square : (L.map fun a => p a*width a*width a).sum≤A*q

theorem rat_mul_le_pair {a b c d : Rat} (h : a≤b) (g : c≤d) (c0 : 0≤c) (b0 : 0≤b) :
    a*c≤b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h c0)
      (Rat.mul_le_mul_of_nonneg_left g b0)

theorem widen_width {α : Type} [DecidableEq α] {f : (α→Bool)→Rat} {a : α} {x y : Rat}
    (h : HasWidth f a x) (c : x≤y) : HasWidth f a y := by
  intro ω
  exact ⟨Rat.le_trans (h ω).1 (Rat.add_le_add_left.mpr c),
    Rat.le_trans (h ω).2 (Rat.add_le_add_left.mpr c)⟩

theorem test_term_read_count {α : Type} [DecidableEq α] (L : List α) (nd : L.Nodup)
    (t : TestTerm α) (K : Nat) (k : t.bits.length≤K) :
    (L.filter (t.inspects)).length≤K := by
  have h : (L.filter t.inspects).length ≤ (t.bits.map Prod.fst).length :=
    List.Nodup.length_le_of_subset (nd.filter _) (fun x hx =>
      TestTerm.inspects_iff.mp (List.mem_filter.mp hx).2)
  exact Nat.le_trans (by simpa only [List.length_map] using h) k

/-- For the ordinary token, outdegree, and path tests the indexing
certificates need only say that each independent coin is read by at
most one term. They need not say that different tests are independent. -/
theorem isolated_exposure_bound {α : Type} [DecidableEq α] (L : List α) (p : α→Rat)
    (N K B : Nat) (M : Rat) (N0 : 0<N) (M0 : 0≤M) (nd : L.Nodup)
    (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (T : List (TestTerm α)) (size : T.length≤B*N)
    (small : ∀ t∈T,t.weight≤M/(N:Rat) ∧ t.bits.length≤K)
    (separated : ∀ a∈L,(T.filter (fun t => t.inspects a)).length≤1) :
    Nonempty (ExposureBound L p ((N:Rat)⁻¹) (M+(K:Rat)*(B:Rat)*M*M) (score T)) := by
  let w := (N:Rat)⁻¹
  let D := M*w
  have w0 : 0≤w := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr N0))
  have D0 : 0≤D := Rat.mul_nonneg M0 w0
  have c0 : 0≤(K:Rat)*(B:Rat)*M*M := Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) M0) M0
  have Dupper : D≤(M+(K:Rat)*(B:Rat)*M*M)*w :=
    Rat.mul_le_mul_of_nonneg_right (by grind) w0
  refine ⟨⟨sensitivity T,?_,?_⟩⟩
  · intro a ha
    have b := sensitivity_cardinal T a D0 (fun t ht => (small t ht).1) (separated a ha)
    rw [Rat.natCast_ofNat,Rat.one_mul] at b
    exact ⟨score_has_width T a,Rat.le_trans b Dupper⟩
  · have rate t (ht : t∈T) : ((L.filter (fun a => t.inspects a)).map p).sum≤(K:Rat) := by
      have a := rat_sum_map_le (L.filter t.inspects) p (fun _ => 1)
        (fun b hb => (law b (List.mem_filter.mp hb).1).2)
      rw [rat_sum_const,Rat.mul_one] at a
      exact Rat.le_trans a (Rat.natCast_le_natCast.mpr (test_term_read_count L nd t K (small t ht).2))
    have tot := weighted_incidence_variance L T p TestTerm.weight (fun a t => t.inspects a)
      1 (K:Rat) D Rat.natCast_nonneg (fun a ha => (law a ha).1)
      (fun t ht => ⟨t.nonneg,(small t ht).1⟩) separated rate
    simp only [←sensitivity_filter,Rat.natCast_ofNat,Rat.one_mul] at tot
    have sum := rat_sum_map_le T TestTerm.weight (fun _ => D) (fun t ht => (small t ht).1)
    rw [rat_sum_const] at sum
    have h := Rat.le_trans sum (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) D0)
    have inv : (N:Rat)*w=1 :=
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr N0))
    rw [Rat.natCast_mul] at h
    have eq : (B:Rat)*(N:Rat)*D=(B:Rat)*M := by dsimp [D]; grind
    rw [eq] at h
    have tail := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) D0)
    have nn := Rat.mul_nonneg M0 w0
    change _≤(M+(K:Rat)*(B:Rat)*M*M)*w
    dsimp [D] at tail
    grind

/-- Large witness tests may share each orientation coin across many
summands. Their two separate width levels are charged exactly, without
treating the legal witnesses as independent. The candidate scores here
are already divided by host order. -/
theorem witness_exposure_bound (R : Graph v) (gsize : g≤2*v) (v0 : 0<v)
    (p : Address v g→Rat) (law : ∀ b∈allAddresses R g,0≤p b ∧ p b≤1)
    (y : Fin v) (i : Fin g) (x : Fin v) (T : List (Candidate y i x))
    (nd : (T.map Candidate.key).Nodup)
    (M : Rat) (M0 : 0≤M) (small : ∀ t∈T,t.weight≤M*((v:Rat)⁻¹)*((v:Rat)⁻¹)) :
    Nonempty (ExposureBound (allAddresses R g) p ((v:Rat)⁻¹) (2*M+38*M*M)
      (score (T.map Candidate.test))) := by
  let L := allAddresses R g
  let q := (v:Rat)⁻¹
  let W := M*q*q
  let C := 2*M+38*M*M
  have vpos : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have q0 : 0≤q := Rat.le_of_lt (Rat.inv_pos.mpr vpos)
  have vq : (v:Rat)*q=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt vpos)
  have v1 : 1≤(v:Rat) := by exact_mod_cast (show 1≤v by omega)
  have q1 : q≤1 := by
    have h := Rat.mul_le_mul_of_nonneg_right v1 q0
    rw [Rat.one_mul,vq] at h
    exact h
  have W0 : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg M0 q0) q0
  have hi : ((max v g:Nat):Rat)≤2*(v:Rat) := by
    have h := show max v g≤2*v from Nat.max_le.mpr ⟨by omega,gsize⟩
    exact_mod_cast h
  have hcompare := Rat.mul_le_mul_of_nonneg_right hi W0
  have hpos : 0≤((max v g:Nat):Rat)*W := Rat.mul_nonneg Rat.natCast_nonneg W0
  have MM0 : 0≤38*M*M := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤38) M0) M0
  have hbig : ((max v g:Nat):Rat)*W≤2*M*q := by dsimp [W] at hcompare; grind
  have hsmall : W≤2*M*q := by
    have h := Rat.mul_le_mul_of_nonneg_left q1 (Rat.mul_nonneg M0 q0)
    dsimp [W]
    grind
  have hh : 2*M*q≤C*q := Rat.mul_le_mul_of_nonneg_right (by dsimp [C]; grind) q0
  let d := witnessWidth y i x W
  refine ⟨⟨d,?_,?_⟩⟩
  · intro a _
    refine ⟨witness_width T nd W W0 small a,?_⟩
    unfold d witnessWidth
    split <;> exact Rat.le_trans (by assumption) hh
  · have h := witness_variance_shape L (allAddr_nd R g) y i x W 1 W0 (by decide)
    simp only [Rat.one_mul] at h
    change (L.map (fun a => 2*d a*d a)).sum≤_ at h
    have decline := rat_sum_map_le L (fun a => p a*d a*d a) (fun a => 2*d a*d a) (fun a ha => by
      have d0 : 0≤d a := by unfold d witnessWidth; split <;> assumption
      exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
        (Rat.le_trans (law a ha).2 (by decide : (1:Rat)≤2)) d0) d0)
    have a : ((2*v+g:Nat):Rat)≤4*(v:Rat) := by
      have r : 2*v+g≤4*v := by omega
      exact_mod_cast r
    have b : (L.length:Rat)≤3*(v:Rat)*(v:Rat) := by
      have r := allAddr_budget R g gsize
      have h := Rat.natCast_le_natCast.mpr r
      simpa only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,Rat.pow_succ,Rat.pow_zero,
        Rat.one_mul,Rat.mul_assoc] using h
    have lhalf : 0≤2*M*q := Rat.mul_nonneg (Rat.mul_nonneg (by decide) M0) q0
    have large := rat_mul_le_pair (Rat.mul_le_mul_of_nonneg_left hbig (by decide : (0:Rat)≤2))
      hbig hpos (Rat.mul_nonneg (by decide : (0:Rat)≤2) lhalf)
    have large0 : 0≤2*(((max v g:Nat):Rat)*W)*(((max v g:Nat):Rat)*W) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) hpos) hpos
    have Lupper := rat_mul_le_pair a large large0
      (Rat.mul_nonneg (by decide : (0:Rat)≤4) (Rat.le_of_lt vpos))
    have small0 : 0≤2*W*W := Rat.mul_nonneg (Rat.mul_nonneg (by decide) W0) W0
    have Supper := Rat.mul_le_mul_of_nonneg_right b small0
    have total := Rat.le_trans decline (Rat.le_trans h (rat_add_le Lupper Supper))
    have eq1 : 4*(v:Rat)*(2*(2*M*q)*(2*M*q))=32*M*M*q := by grind
    have eq2 : (3*(v:Rat)*(v:Rat))*(2*W*W)=6*M*M*q*q := by dsimp [W]; grind
    rw [eq1,eq2] at total
    have second := Rat.mul_le_mul_of_nonneg_left q1
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤6) M0) M0) q0)
    have pass : (L.map fun a => p a*d a*d a).sum≤C*q := by dsimp [C]; grind
    exact pass

end BHPT.TerminalMoments
