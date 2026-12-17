module
public import BHPT.PathCaseJ1MateCount

@[expose] public section

namespace BHPT.PathCase.StageG.J1Census
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinSample BHPT.SmallCore Relabel Engine

variable {b : Nat}
local notation "V" => Fin (hostOrder b)

private theorem widen {A : List V} {F : List V→Rat} {c d : Rat}
    (h : c≤d) (w : Width A (2*b) F c) : Width A (2*b) F d := by
  intro W len wn sub u hu v hv
  have e := w W len wn sub u hu v hv
  exact ⟨by have k:=e.1; grind only,by have k:=e.2; grind only⟩

private theorem full {A W : List V} (nd : A.Nodup)
    (wn : W.Nodup) (len : W.length=A.length) (sub : W⊆A) : W.Perm A := by
  apply (List.perm_ext_iff_of_nodup wn nd).mpr
  intro a
  refine ⟨fun h => sub h,fun ha => ?_⟩
  apply Classical.byContradiction
  intro na
  have e : W⊆A.erase a := fun v hv =>
    (List.mem_erase_of_ne (fun (e : v=a) => na (e ▸ hv))).mpr (sub hv)
  have l := wn.length_le_of_subset e
  rw [List.length_erase_of_mem ha] at l
  have k := List.length_pos_of_mem ha
  omega

/-- Add one single-label-weight J1 observation per active host to the
original C permutation's paired and oriented endpoint tests. Its own
width depends on the maximum repeated pair count Q, not total degree.
The master width also covers exactly the pre-existing observers (M). -/
theorem choose_stageC_mate_stars {ι κ : Type}
    (A : List V) (K M Q : Nat) (nd : A.Nodup) (len : A.length=2*b) (bn : 1≤b)
    (T : List ι) (U : List κ) (many : T.length+U.length+A.length≤(2*b)^K)
    (p q : ι→V→Bool) (E : κ→List (V×V)) (s t : κ→Bool)
    (active : ∀ i∈U,∀ e∈E i,e.1∈A ∧ e.2∈A ∧ e.1≠e.2)
    (cap : ∀ i∈U,∀ x∈A,(E i).countP (contains x)≤M)
    (B : List (V×V)) (ba : ∀ e∈B,e.1∈A ∧ e.2∈A ∧ e.1≠e.2)
    (bc : ∀ x∈A, ∀ y∈A, y≠x →
      B.countP (fun e => decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x))) ≤ Q)
    (z : Rat) (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 (max M Q):Nat):Rat)≤1/2)
    (variance :
      let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 (max M Q):Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2) :
    ∃ W : List V,W.Perm A ∧
      (∀ i∈T,
        let μ := (b:Rat) * ((A.countP (p i):Rat)*(A.countP (q i):Rat) -
          (A.countP (fun x => p i x && q i x):Rat)) *
            ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹));
        let X := permIndexScore b (fun x y => p i x && q i y) W;
        -z<X-μ ∧ X-μ<z) ∧
      (∀ i∈U,
        let μ := ((E i).length:Rat)*((sideWays b (s i) (t i):Rat) *
          ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)));
        let X := endpointScore b (E i) (s i) (t i) W;
        -z<X-μ ∧ X-μ<z) ∧
      (∀ x∈A, Near (mateScore B x W) ((star B x).length/2:Rat) z) := by
  let F : (ι ⊕ κ) ⊕ V → List V → Rat :=
    Sum.elim (Sum.elim (fun i => permIndexScore b (fun x y => p i x && q i y))
      (fun i => endpointScore b (E i) (s i) (t i))) (mateScore B)
  let S : List ((ι ⊕ κ) ⊕ V) :=
    (T.map (Sum.inl ∘ Sum.inl) ++ U.map (Sum.inl ∘ Sum.inr)) ++ A.map Sum.inr
  let D : Nat := max 1 (max M Q)
  let w : Rat := (2*D:Nat)
  have sz : S.length≤(2*b)^K := by simpa only [S,List.length_append,List.length_map] using many
  have wl (k : Nat) (h : k≤D) : ((2*k:Nat):Rat)≤w :=
    Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left 2 h)
  have fw : ∀ i∈S,Width A (2*b) (F i) w := by
    intro i hi
    rcases i with (i|i)|x
    · exact widen (by simpa only [Nat.mul_one,Rat.natCast_ofNat] using wl 1 (Nat.le_max_left ..))
        (perm_index_width A b _)
    · have iu : i∈U := by simpa [S] using hi
      exact widen (wl M (Nat.le_trans (Nat.le_max_left M Q) (Nat.le_max_right ..)))
        (endpoint_width A b M (E i) (s i) (t i) (cap i iu))
    · have hx : x∈A := by simpa [S] using hi
      exact widen (wl Q (Nat.le_trans (Nat.le_max_right M Q) (Nat.le_max_right ..)))
        (mate_width A B x Q (fun e h => (ba e h).2.2) (bc x hx))
  obtain ⟨W,wl',wn,sub,h⟩ := choose_uniform_at_scale A (2*b) (2*b) K nd (by omega)
    (by omega) z z0 S sz F w Rat.natCast_nonneg jump variance fw
  refine ⟨W,full nd wn (by omega) sub,?_,?_,?_⟩
  · intro i hi
    have e := h (.inl (.inl i)) (by simp [S,hi])
    dsimp only [F,Sum.elim] at e
    have m := paired_product_center A b nd len (p i) (q i)
    exact (show -z<_ - _ ∧ _ - _<z from m ▸ e)
  · intro i hi
    have e := h (.inl (.inr i)) (by simp [S,hi])
    dsimp only [F,Sum.elim] at e
    rw [endpoint_score_mean A b nd len (s i) (t i) (E i) (active i hi)] at e
    exact e
  · intro x hx
    have e := h (.inr x) (by simp [S,hx])
    dsimp only [F,Sum.elim] at e
    rw [mate_mean A B x nd len bn (fun p h => ⟨(ba p h).1,(ba p h).2.1⟩)] at e
    exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.StageG.J1Census
