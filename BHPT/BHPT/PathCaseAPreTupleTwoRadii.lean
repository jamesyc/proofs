module
public import BHPT.PathCaseAPreTupleMenu

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.PublicBulk
open Coins Nibble PinColor BulkSnapshot
variable {v g c K D b r : Nat} {P : BulkPaint v g c}
    {α ρ : Rat} (B : PublicBulk P K D b r α ρ)
    {A : NativeAnchorPaint v g c} {tag : Fin c} {C f p : Rat}
    (S : BulkSpokes A tag C f) (W : List (BulkWriter v p)) (one : 1≤α) (k : Nat)

/-- Ordinary menus use the full board reach. Predictor source tuples
use the genuinely smaller pre-paint query radius. Both are sampled on
the same native tape. -/
noncomputable def pathTupleMenuAt : List (AtomTupleForecast v g c) :=
  catalogueOf B.jobs ++ ((List.finRange v).flatMap (fun y=>
    S.registers (hubIncidence (rosterHome B.roster)) k y W K one))

theorem path_tuple_split_board_mem : catalogueOf B.jobs⊆B.pathTupleMenuAt S W one k :=
  fun _ h=>List.mem_append_left _ h

theorem path_tuple_split_source_mem (y : Fin v) :
    S.registers (hubIncidence (rosterHome B.roster)) k y W K one⊆B.pathTupleMenuAt S W one k :=
  fun _ h=>List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,List.mem_finRange _,h⟩)

theorem path_tuple_split_count (j m : Nat) (v2 : 2≤v) (guests : g≤2*v) (colors : c≤v) (rank : K+1≤v)
    (jobs : B.jobs.length≤v^j) (writers : W.length≤v^m) :
    (B.pathTupleMenuAt S W one k).length≤v^(max (j+(3*K+1)) (m+3*K+12)+1) := by
  have v0 : 0<v := by omega
  have b := B.count v2 jobs
  have t := flatMap_length_bound (List.finRange v)
    (fun y=>S.registers (hubIncidence (rosterHome B.roster)) k y W K one) (v^(m+3*K+11))
    (fun y _=>S.registers_size _ _ y W K one v2 guests colors rank writers)
  rw [List.length_finRange,←Nat.pow_succ'] at t
  let E := max (j+(3*K+1)) (m+3*K+12)
  have a := Nat.le_trans b (Nat.pow_le_pow_right v0 (show j+(3*K+1)≤E from Nat.le_max_left ..))
  have u := Nat.le_trans t (Nat.pow_le_pow_right v0 (show m+3*K+11+1≤E from Nat.le_max_right ..))
  simp only [pathTupleMenuAt,List.length_append]
  have sum := Nat.add_le_add a u
  rw [←Nat.mul_two] at sum
  exact Nat.le_trans sum (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ v2)

theorem path_tuple_split_valid (M maxTags : Nat) (larg : 2*K+1≤maxTags) (sources : 4≤maxTags) (nest : k≤r)
    (ordinary : bulkCatalogueBound K α ρ≤M) (source : C^5*(α^3*C)≤(M:Rat))
    (t : AtomTupleForecast v g c) (m : t∈B.pathTupleMenuAt S W one k) :
    t.tags.length≤maxTags ∧ ((v^t.free:Nat):Rat)*t.range≤(M:Rat) ∧
    (∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun x y=>
      ¬PairWithin (hubIncidence (rosterHome B.roster)) k
        (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) := by
  rcases List.mem_append.mp m with board|rest
  · obtain ⟨tags,cap⟩ := catalogue_envelope B.jobs B.calibration B.positive B.probability board
    exact ⟨Nat.le_trans tags larg,Rat.le_trans cap (Rat.natCast_le_natCast.mpr ordinary),
      fun T m h=>(B.apart board T m h).imp (fun u p=>u (pair_widen nest p))⟩
  · obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp rest
    have z := S.registers_price _ _ y W K one hy
    exact ⟨Nat.le_trans z.1.2.1 sources,S.registers_cap _ _ y W K one hy source,z.1.2.2⟩

theorem path_tuple_split_sample (st : BulkStatus v g) (σ : BulkTape v g c) (δ e : Rat)
    (read : ∀ t∈B.pathTupleMenuAt S W one k,
      Box (scoreOf (t.colorRows P.stock st) σ-
        t.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) :
    B.Sample st σ δ e ∧
    ∀ y t,t∈S.registers (hubIncidence (rosterHome B.roster)) k y W K one→
      Box (scoreOf (t.colorRows P.stock st) σ-
        t.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e))) :=
  ⟨fun _ h=>read _ (B.path_tuple_split_board_mem S W one k h),
    fun y _ h=>read _ (B.path_tuple_split_source_mem S W one k y h)⟩

end BHPT.AtomPrep.PinMerge.PublicBulk
