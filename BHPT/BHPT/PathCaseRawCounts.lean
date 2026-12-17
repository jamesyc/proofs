module
public import BHPT.PathCaseRawTests
public import BHPT.StockConcentration

@[expose] public section

/-! Evaluate the realized A masks as actual sets in the raw graph.
All test products refer to the same witness draw; overlaps between
different tests do not create any additional probability assumptions. -/

namespace BHPT.PathCase.RawStar
open Coins Nibble TerminalMoments BHPT.SmallCore

variable {v g : Nat} (C : RawStar v g)

theorem hit_iff (ω : RawAddress v g → Bool) (z : C.Target) :
    takes (C.bits z) ω = true ↔
      (∀ x∈C.centers,(rawGraph ω).Adj x z.val) ∧
       (∀ p ∈ C.flags, rawAllowed ω p.1 z.val = p.2) := by
  constructor
  · intro h
    have h := List.all_eq_true.mp h
    constructor
    · intro x hx
      let a : {x // x∈C.centers} := ⟨x,hx⟩
      let K : RawAddress v g × Bool := (.inl (Edge.ofDistinct x z.val (C.target_ne z a)),true)
      have hm : K∈C.bits z := List.mem_append_left _
        (List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩)
      have e := h K hm
      apply (raw_adj ω (C.target_ne z a)).mpr
      have E : true = ω (.inl (Edge.ofDistinct a.val z.val (C.target_ne z a))) := by
        simpa only [K,validBit,beq_iff_eq] using e
      exact E.symm
    · intro p hp
      let K : RawAddress v g × Bool := (.inr (p.1,z.val),p.2)
      have hm : K∈C.bits z := List.mem_append_right _
        (List.mem_map.mpr ⟨p,hp,rfl⟩)
      have e := h K hm
      have E : p.2 = rawAllowed ω p.1 z.val := by
        simpa only [K,validBit,beq_iff_eq,rawAllowed] using e
      exact E.symm
  · intro h
    apply List.all_eq_true.mpr
    intro a ma
    rw [bits,List.mem_append] at ma
    rcases ma with p | p
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
      have e := (raw_adj ω (C.target_ne z x)).mp (h.1 x.val x.property)
      simpa only [validBit,beq_iff_eq] using e.symm
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp p
      have e := h.2 q hq
      simpa only [validBit,beq_iff_eq,rawAllowed] using e.symm

def hits (ω : RawAddress v g → Bool) : List (Fin v) :=
  (C.targets.attach.filter fun z => takes (C.bits z) ω).map Subtype.val

theorem mem_hits (ω : RawAddress v g → Bool) (z : Fin v) :
    z∈C.hits ω ↔ (∀ x∈C.centers,(rawGraph ω).Adj x z) ∧
      (∀ p ∈ C.flags, rawAllowed ω p.1 z = p.2) := by
  constructor
  · intro h
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp h
    exact (C.hit_iff ω a).mp (List.mem_filter.mp ma).2
  · intro h
    have q : z∈C.targets := Hall.mem_without.mpr
      ⟨List.mem_finRange _,fun hz => (rawGraph ω).adj_irrefl z (h.1 z hz)⟩
    let t : C.Target := ⟨z,q⟩
    exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_attach _ _,(C.hit_iff ω t).mpr h⟩,rfl⟩

theorem score_holds (ω : RawAddress v g → Bool) :
    score C.slab ω = ((C.hits ω).length:Rat)*(v:Rat)⁻¹ := by
  unfold score slab hits
  rw [List.map_map,List.length_map]
  change (C.targets.attach.map (fun t => (v:Rat)⁻¹ * indicator (takes (C.bits t) ω))).sum = _
  rw [rat_sum_map_scale]
  have e : (C.targets.attach.map fun t => indicator (takes (C.bits t) ω)).sum =
      (((C.targets.attach.filter fun t => takes (C.bits t) ω).length:Nat):Rat) := by
    unfold indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
  rw [e,Rat.mul_comm]

def forecast (p : Rat) (s : Fin g → Rat) : Rat :=
  ((C.targets.length:Nat):Rat) * (v:Rat)⁻¹ *
    (p^C.centers.length*(C.flags.map (fun a => prescribedWeight (s a.1) (some a.2))).prod)

theorem forecast_exact (p : Rat) (s : Fin g → Rat) :
    expectation (rawLaw p s) (rawAddresses v g) (score C.slab) = C.forecast p s := by
  have e : score C.slab = (fun ω => (C.targets.attach.map (fun a => (C.term a).score ω)).sum) := by
    funext ω
    simp only [score,slab,List.map_map,Function.comp_def]
  rw [e,expectation_sum]
  rw [List.map_congr_left (fun a _ => C.term_mean p s a),rat_sum_const,List.length_attach]
  unfold forecast
  rw [Rat.mul_assoc]

/-- Actual A1 test family on one raw tape, with a concrete uniform
cutoff. The inputs are finite lists of the desired genuine indexed
tests, not a hypothesized quasirandom realization. -/
theorem choose_tests (T : List (RawStar v g)) (K r : Nat) (z p : Rat) (s : Fin g → Rat)
    (zp : 0<z) (pLaw : 0≤p ∧ p≤1) (sLaw : ∀ i,0≤s i ∧ s i≤1)
    (large : rawCutoff K z (1+(r:Rat)) ≤ v) (testCount : T.length≤v^K)
    (ranks : ∀ t∈T,t.centers.length+t.flags.length≤r) :
    ∃ ω∈outcomes (rawAddresses v g),∀ t∈T,
      -z < ((t.hits ω).length:Rat)*(v:Rat)⁻¹-t.forecast p s ∧
        ((t.hits ω).length:Rat)*(v:Rat)⁻¹-t.forecast p s < z := by
  have lc : rawCutoff K z (1+(r:Rat)*1)≤v := by simpa only [Rat.mul_one] using large
  obtain ⟨ω,hw,ha⟩ := chooseRawUnits K r 1 z zp v lc (rawAddresses v g) (rawLaw p s) T
    RawStar.slab (allAddr_nd _ _) (rawLaw_valid p s pLaw sLaw) testCount
    (fun t _ => by simpa only [Nat.one_mul] using t.slab_length)
    (fun t ht a ha => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨by simp [term,Rat.div_def],(t.bits_length w).symm ▸ ranks t ht⟩)
    (fun t _ a _ => t.slab_reads a)
  exact ⟨ω,hw,fun t ht => by simpa only [score_holds,forecast_exact] using ha t ht⟩

end BHPT.PathCase.RawStar
