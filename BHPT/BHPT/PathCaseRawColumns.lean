module
public import BHPT.PathCaseRawCounts

@[expose] public section

/-! Stage-A2 genuine column counts. Read addresses retain both guest
and host names. Opposite polarities on the same site are excluded by
the inventory's distinct fixed labels, not assigned independent bits. -/

namespace BHPT.PathCase
open Coins Nibble TerminalMoments

variable {v g : Nat}

structure RawColumn (v g : Nat) where
  rows : List (Fin g)
  flags : List (Fin v × Bool)
  rowsDistinct : rows.Nodup
  flagsDistinct : (flags.map Prod.fst).Nodup

namespace RawColumn
variable (C : RawColumn v g)

def bits (i : Fin g) : List (RawAddress v g × Bool) :=
  C.flags.map (fun q => (.inr (i,q.1),q.2))

theorem bit_mem {i : Fin g} {a : RawAddress v g} :
    a∈(C.bits i).map Prod.fst ↔ ∃ q∈C.flags,a=.inr (i,q.1) := by
  simp only [bits,List.map_map,Function.comp_def,List.mem_map]
  exact ⟨fun ⟨q,h,e⟩ => ⟨q,h,e.symm⟩,fun ⟨q,h,e⟩ => ⟨q,h,e.symm⟩⟩

theorem bits_nd (i : Fin g) : ((C.bits i).map Prod.fst).Nodup := by
  rw [bits,List.map_map]
  refine List.pairwise_map.mpr ((List.pairwise_map.mp C.flagsDistinct).imp (fun {a b} ne e => ?_))
  change (Sum.inr (i,a.1) : RawAddress v g) = Sum.inr (i,b.1) at e
  exact ne (congrArg (fun q : Fin g×Fin v => q.2) (Sum.inr.inj e))

theorem bits_sub (i : Fin g) : (C.bits i).map Prod.fst ⊆ rawAddresses v g := by
  intro a ma
  obtain ⟨q,_,rfl⟩ := (C.bit_mem).mp ma
  exact allAddr_slot _ _

def unitWeight (n : Nat) : Rat := (n:Rat)⁻¹

theorem unitWeight_nonneg (n : Nat) : 0≤unitWeight n := by
  cases n with
  | zero => simp only [unitWeight,Rat.natCast_ofNat,Rat.inv_zero,Rat.le_refl]
  | succ n => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))

def term (i : Fin g) : TestTerm (RawAddress v g) :=
  ⟨C.bits i,unitWeight v,unitWeight_nonneg v⟩

def slab : List (TestTerm (RawAddress v g)) := C.rows.map C.term

theorem slab_reads (a : RawAddress v g) : (C.slab.filter (·.inspects a)).length≤1 := by
  rw [slab,List.filter_map,List.length_map]
  apply singleton_count_by_unique C.rows C.rowsDistinct
  intro i j _ _ ai aj
  obtain ⟨x,_,xe⟩ := (C.bit_mem).mp (TestTerm.inspects_iff.mp ai)
  obtain ⟨y,_,ye⟩ := (C.bit_mem).mp (TestTerm.inspects_iff.mp aj)
  exact congrArg Prod.fst (Sum.inr.inj (xe.symm.trans ye))

def hits (ω : RawAddress v g → Bool) : List (Fin g) :=
  C.rows.filter (fun i => takes (C.bits i) ω)

theorem mem_hits (ω : RawAddress v g → Bool) (i : Fin g) :
    i∈C.hits ω ↔ i∈C.rows ∧ ∀ p∈C.flags,rawAllowed ω i p.1=p.2 := by
  simp only [hits,List.mem_filter,takes,List.all_eq_true,bits,List.mem_map,validBit,beq_iff_eq]
  constructor
  · rintro ⟨i0,h⟩
    exact ⟨i0,fun p hp => (h _ ⟨p,hp,rfl⟩).symm⟩
  · rintro ⟨i0,h⟩
    refine ⟨i0,?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact (h p hp).symm

theorem score_exact (ω : RawAddress v g → Bool) :
    score C.slab ω = ((C.hits ω).length:Rat)*(v:Rat)⁻¹ := by
  unfold score slab hits
  rw [List.map_map]
  change (C.rows.map (fun i => (v:Rat)⁻¹*indicator (takes (C.bits i) ω))).sum = _
  rw [rat_sum_map_scale]
  have e : (C.rows.map (fun i => indicator (takes (C.bits i) ω))).sum =
    (((C.rows.filter (fun i => takes (C.bits i) ω)).length:Nat):Rat) := by
    unfold indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
  rw [e,Rat.mul_comm]

def forecast (s : Fin g → Rat) : Rat :=
  (C.rows.map (fun i => (v:Rat)⁻¹*(C.flags.map
    (fun q => prescribedWeight (s i) (some q.2))).prod)).sum

theorem forecast_exact (p : Rat) (s : Fin g → Rat) :
    expectation (rawLaw p s) (rawAddresses v g) (score C.slab) = C.forecast s := by
  have e : score C.slab = (fun ω => (C.rows.map (fun a => (C.term a).score ω)).sum) := by
    funext ω
    simp only [score,slab,List.map_map,Function.comp_def]
  rw [e,expectation_sum]
  unfold forecast
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change expectation _ _ (fun ω => (v:Rat)⁻¹*indicator (takes (C.bits i) ω)) = _
  rw [exp_scale,joint_event (rawLaw p s) (rawAddresses v g) (C.bits i) (allAddr_nd _ _)
    (C.bits_nd i) (C.bits_sub i)]
  simp only [bits,List.map_map,Function.comp_def,rawLaw]

end RawColumn

inductive RawQuery (v g : Nat)
  | neighbors : RawStar v g → RawQuery v g
  | column : RawColumn v g → RawQuery v g

namespace RawQuery

def rank : RawQuery v g → Nat
  | .neighbors C => C.centers.length+C.flags.length
  | .column C => C.flags.length

def rows : RawQuery v g → List (TestTerm (RawAddress v g))
  | .neighbors C => C.slab
  | .column C => C.slab

def actual (ω : RawAddress v g → Bool) : RawQuery v g → Nat
  | .neighbors C => (C.hits ω).length
  | .column C => (C.hits ω).length

def forecast (p : Rat) (s : Fin g → Rat) : RawQuery v g → Rat
  | .neighbors C => C.forecast p s
  | .column C => C.forecast s

theorem score_exact (ω : RawAddress v g → Bool) (Q : RawQuery v g) :
    score Q.rows ω = (Q.actual ω:Rat)*(v:Rat)⁻¹ := by
  cases Q with
  | neighbors C => exact C.score_holds ω
  | column C => exact C.score_exact ω

theorem forecast_exact (p : Rat) (s : Fin g → Rat) (Q : RawQuery v g) :
    expectation (rawLaw p s) (rawAddresses v g) (score Q.rows) = Q.forecast p s := by
  cases Q with
  | neighbors C => exact C.forecast_exact p s
  | column C => exact C.forecast_exact p s

theorem choose (K r : Nat) (z p : Rat) (s : Fin g → Rat) (T : List (RawQuery v g))
    (h0 : 0<z) (phys : 0≤p ∧ p≤1) (guests : ∀ i,0≤s i ∧ s i≤1)
    (gcap : g≤2*v) (size : T.length≤v^K) (maxRank : ∀ t∈T,t.rank≤r)
    (big : rawCutoff K z (1+(r:Rat)*2) ≤ v) :
    ∃ ω∈outcomes (rawAddresses v g),∀ t∈T,
      -z < (t.actual ω:Rat)*(v:Rat)⁻¹-t.forecast p s ∧
        (t.actual ω:Rat)*(v:Rat)⁻¹-t.forecast p s<z := by
  have l (Q : RawQuery v g) : Q.rows.length≤2*v := by
    cases Q with
    | neighbors C => exact Nat.le_trans C.slab_length (by omega)
    | column C =>
      have h := C.rowsDistinct.length_le_of_subset (show C.rows ⊆ List.finRange g from fun _ _ => List.mem_finRange _)
      simpa only [rows,RawColumn.slab,List.length_map,List.length_finRange] using Nat.le_trans h
        (by simpa only [List.length_finRange] using gcap)
  have ranks (Q : RawQuery v g) (h : Q.rank≤r) (t : TestTerm (RawAddress v g)) (ht : t∈Q.rows) :
      t.weight≤1/(v:Rat) ∧ t.bits.length≤r := by
    cases Q with
    | neighbors C =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨by simp [RawStar.term,Rat.div_def],(C.bits_length i).symm ▸ h⟩
    | column C =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      refine ⟨by simp [RawColumn.term,RawColumn.unitWeight,Rat.div_def],?_⟩
      simpa only [rank,RawColumn.term,RawColumn.bits,List.length_map] using h
  have sep (Q : RawQuery v g) (a : RawAddress v g) : (Q.rows.filter (·.inspects a)).length≤1 := by
    cases Q with
    | neighbors C => exact C.slab_reads a
    | column C => exact C.slab_reads a
  obtain ⟨ω,hw,res⟩ := chooseRawUnits K r 2 z h0 v big (rawAddresses v g) (rawLaw p s) T
    rows (allAddr_nd _ _) (rawLaw_valid _ _ phys guests) size
    (fun t _ => l t) (fun t h => ranks t (maxRank t h)) (fun t _ a _ => sep t a)
  exact ⟨ω,hw,fun t h => by simpa only [score_exact,forecast_exact] using res t h⟩

end RawQuery
end BHPT.PathCase
