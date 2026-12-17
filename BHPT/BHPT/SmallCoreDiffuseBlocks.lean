module
public import BHPT.SmallCoreDiffuseClass

@[expose] public section

/-! Allocate actual labeled diffuse guests to full same-class blocks.
Keep the unmatched original IDs separate, one short residual per class. -/
namespace BHPT.SmallCore.DiffuseOwner

private theorem split_fixed (b : Nat) (b0 : 0<b) (L : List α) :
    ∃ C : List (List α), ∃ R : List α,
      (∀ B∈C,B.length=b) ∧ R.length<b ∧ C.flatten++R=L := by
  by_cases h : L.length<b
  · exact ⟨[],L,by simp,h,rfl⟩
  · have fits : b≤L.length := by omega
    obtain ⟨C,R,sized,short,exactL⟩ := split_fixed b b0 (L.drop b)
    refine ⟨L.take b::C,R,?_,short,?_⟩
    · intro B hB
      rcases List.mem_cons.mp hB with eq | tail
      · simp [eq,List.length_take,Nat.min_eq_left fits]
      · exact sized B tail
    · simpa only [List.flatten_cons,List.append_assoc,exactL] using
        List.take_append_drop b L
termination_by L.length
decreasing_by simp only [List.length_drop]; omega

private theorem fixed_within
    {L R : List α} {C : List (List α)} (eq : C.flatten++R=L)
    {B : List α} (hB : B∈C) : B⊆L := by
  intro i hi
  rw [←eq]
  exact List.mem_append_left R (List.mem_flatten_of_mem hB hi)

private theorem classified_blocks {α κ : Type} [DecidableEq κ] (key : α→κ)
    (b : Nat) (b0 : 0<b) (keys : List κ) (L : List α)
    (covers : ∀ x∈L,key x∈keys) :
    ∃ C : List (List α), ∃ R : List α,
      (∀ B∈C,B.length=b ∧ ∃ k,∀ i∈B,key i=k) ∧
      R.length≤keys.length*(b-1) ∧ (C.flatten++R).Perm L := by
  induction keys generalizing L with
  | nil =>
    have empty : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using covers x hx)
    subst L
    exact ⟨[],[],by simp,by simp,List.Perm.refl _⟩
  | cons k K ih =>
    let Y := L.filter (fun a => decide (key a=k))
    let X := L.filter (fun a => !decide (key a=k))
    obtain ⟨C,R,sized,short,split⟩ := split_fixed b b0 Y
    have xc x (hx : x∈X) : key x∈K := by
      have e := List.mem_filter.mp hx
      have ne : key x≠k := by simpa using e.2
      exact (List.mem_cons.mp (covers x e.1)).resolve_left ne
    obtain ⟨D,U,valid,cap,rest⟩ := ih X xc
    refine ⟨C++D,R++U,?_,?_,?_⟩
    · intro B hB
      rcases List.mem_append.mp hB with cm | dm
      · refine ⟨sized B cm,k,fun i im => ?_⟩
        have y : i∈Y := fixed_within split cm im
        simpa using (List.mem_filter.mp y).2
      · exact valid B dm
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · have join : ((C.flatten++R)++(D.flatten++U)).Perm L := by
        rw [split]
        exact (rest.append_left Y).trans (List.filter_append_perm _ _)
      rw [List.flatten_append]
      simp only [List.append_assoc] at join ⊢
      have swap := ((List.perm_append_comm (l₁:=D.flatten) (l₂:=R)).append_right U).append_left C.flatten
      simp only [List.append_assoc] at swap
      exact swap.trans join

open SafePairs BlockEligibility SampleFactorial.Tickets

def sizeClassCount (ρ : Rat) : Nat := (((2:Rat)/ρ).floor).toNat+1

def sizeClassKeys (ρ : Rat) : List Int := (List.range (sizeClassCount ρ)).map Int.ofNat

theorem sizeClass_mem_keys {F : Family m} (i : Fin m) {n : Nat} (n0 : 0<n)
    (ρ : Rat) (ρ0 : 0<ρ) (cap : (F i).size≤2*n) : sizeClass F ρ n i∈sizeClassKeys ρ := by
  let w := ρ*(n:Rat)
  have w0 : 0<w := Rat.mul_pos ρ0 (Rat.natCast_pos.mpr n0)
  let x := ((F i).size:Rat)/w
  have x0 : 0≤x := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr w0))
  have upper : x≤(2:Rat)/ρ := by
    apply Rat.le_of_mul_le_mul_right _ w0
    change ((F i).size:Rat)/w*w≤(2:Rat)/ρ*w
    rw [Rat.div_mul_cancel (Rat.ne_of_gt w0)]
    have hc := Rat.natCast_le_natCast.mpr cap
    push_cast at hc
    unfold w
    rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt ρ0)]
    exact hc
  have f0 : 0≤x.floor := (Rat.le_floor_iff).mpr (by simpa using x0)
  have fmax : x.floor≤((2:Rat)/ρ).floor :=
    (Rat.le_floor_iff).mpr (Rat.le_trans (Rat.floor_le x) upper)
  refine List.mem_map.mpr ⟨x.floor.toNat,List.mem_range.mpr ?_,?_⟩
  · unfold sizeClassCount
    omega
  · exact Int.toNat_of_nonneg f0

/-- Enumerate a finite cover of the actual size-class keys and allocate
distinct original labels to disjoint full blocks, starting each one with
the literal owner placement. No earlier packing or donor stock is inferred
for the discarded short class tails. -/
theorem allocate_original_diffuse {m : Nat} (F : Family m) (L : List (Fin m))
    (labels : L.Nodup) (b n : Nat) (ρ : Rat) (n4 : 4≤n)
    (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/400000) (bLarge : ownerCutoff≤b)
    (minGuest : ∀ i∈L,(n:Rat)/2≤((F i).size:Rat))
    (maxGuest : ∀ i∈L,(F i).size≤2*n)
    (coreSmall : ∀ i∈L,((F i).coreCount:Rat)≤(n:Rat)/8)
    (diffuse : ∀ i∈L,∀ u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤ρ*(n:Rat)) :
    ∃ C : List (List (Fin m)), ∃ R : List (Fin m),
      (C.flatten++R).Nodup ∧ (C.flatten++R).Perm L ∧ R.length≤sizeClassCount ρ*(b-1) ∧
      ∀ B∈C,∃ len : B.length=b,
        let localF : Family b := fun i => F (B.get (Fin.cast len.symm i))
        Nonempty (Prepared localF (exactMean localF) ρ) := by
  have b0 : 0<b := by unfold ownerCutoff at bLarge; omega
  obtain ⟨C,R,valid,short,perm⟩ := classified_blocks (sizeClass F ρ n) b b0 (sizeClassKeys ρ) L
    (fun i hi => sizeClass_mem_keys i (by omega) ρ ρ0 (maxGuest i hi))
  have bound : R.length≤sizeClassCount ρ*(b-1) := by simpa [sizeClassKeys] using short
  refine ⟨C,R,perm.nodup_iff.mpr labels,perm,bound,?_⟩
  intro B hb
  obtain ⟨len,k,hk⟩ := valid B hb
  refine ⟨len,?_⟩
  intro localF
  let index (i : Fin b) := B.get (Fin.cast len.symm i)
  have ib (i : Fin b) : index i ∈ B := List.get_mem _ _
  have il (i : Fin b) : index i ∈ L := perm.mem_iff.mp (List.mem_append_left R
    (List.mem_flatten_of_mem hb (ib i)))
  apply prepare_of_size_class localF n ρ k n4 ρ0 ρtiny bLarge
  · intro i
    exact hk (index i) (ib i)
  · exact fun i => minGuest _ (il i)
  · exact fun i => maxGuest _ (il i)
  · exact fun i => coreSmall _ (il i)
  · exact fun i => diffuse _ (il i)

end BHPT.SmallCore.DiffuseOwner
