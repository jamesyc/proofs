module
public import BHPT.PathCaseAColorBudget

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.PublicBulk
open Coins Nibble PinColor BulkSnapshot
variable {v g c K D b r : Nat} {P : BulkPaint v g c}
    {α ρ : Rat} (B : PublicBulk P K D b r α ρ)
    {A : NativeAnchorPaint v g c} {tag : Fin c} {C f p : Rat}
    (S : BulkSpokes A tag C f) (W : List (BulkWriter v p)) (one : 1≤α)

noncomputable def pathTupleMenu : List (AtomTupleForecast v g c) :=
  catalogueOf B.jobs ++ ((List.finRange v).flatMap (fun y=>
    S.registers (hubIncidence (rosterHome B.roster)) r y W K one))

theorem path_tuple_board_mem : catalogueOf B.jobs⊆B.pathTupleMenu S W one :=
  fun _ h=>List.mem_append_left _ h

theorem path_tuple_source_mem (y : Fin v) :
    S.registers (hubIncidence (rosterHome B.roster)) r y W K one⊆B.pathTupleMenu S W one :=
  fun _ h=>List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,List.mem_finRange _,h⟩)

theorem path_tuple_count (j m : Nat) (v2 : 2≤v) (guests : g≤2*v) (colors : c≤v) (rank : K+1≤v)
    (jobs : B.jobs.length≤v^j) (writers : W.length≤v^m) :
    (B.pathTupleMenu S W one).length≤v^(max (j+(3*K+1)) (m+3*K+12)+1) := by
  have v0 : 0<v := by omega
  have b := B.count v2 jobs
  have t := flatMap_length_bound (List.finRange v)
    (fun y=>S.registers (hubIncidence (rosterHome B.roster)) r y W K one) (v^(m+3*K+11))
    (fun y _=>S.registers_size _ _ y W K one v2 guests colors rank writers)
  rw [List.length_finRange,←Nat.pow_succ'] at t
  let E := max (j+(3*K+1)) (m+3*K+12)
  have a := Nat.le_trans b (Nat.pow_le_pow_right v0 (show j+(3*K+1)≤E from Nat.le_max_left ..))
  have u := Nat.le_trans t (Nat.pow_le_pow_right v0 (show m+3*K+11+1≤E from Nat.le_max_right ..))
  simp only [pathTupleMenu,List.length_append]
  have sum := Nat.add_le_add a u
  rw [←Nat.mul_two] at sum
  exact Nat.le_trans sum (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ v2)

theorem path_tuple_valid (M maxTags : Nat) (larg : 2*K+1≤maxTags) (sources : 4≤maxTags)
    (ordinary : bulkCatalogueBound K α ρ≤M) (source : C^5*(α^3*C)≤(M:Rat))
    (t : AtomTupleForecast v g c) (m : t∈B.pathTupleMenu S W one) :
    t.tags.length≤maxTags ∧ ((v^t.free:Nat):Rat)*t.range≤(M:Rat) ∧
    (∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun x y=>
      ¬PairWithin (hubIncidence (rosterHome B.roster)) r
        (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) := by
  rcases List.mem_append.mp m with board|rest
  · obtain ⟨tags,cap⟩ := catalogue_envelope B.jobs B.calibration B.positive B.probability board
    exact ⟨Nat.le_trans tags larg,Rat.le_trans cap (Rat.natCast_le_natCast.mpr ordinary),
      B.apart board⟩
  · obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp rest
    have z := S.registers_price _ _ y W K one hy
    exact ⟨Nat.le_trans z.1.2.1 sources,S.registers_cap _ _ y W K one hy source,z.1.2.2⟩

theorem path_tuple_sample (st : BulkStatus v g) (σ : BulkTape v g c) (δ e : Rat)
    (read : ∀ t∈B.pathTupleMenu S W one,
      Box (scoreOf (t.colorRows P.stock st) σ-
        t.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) :
    B.Sample st σ δ e ∧
    ∀ y t,t∈S.registers (hubIncidence (rosterHome B.roster)) r y W K one→
      Box (scoreOf (t.colorRows P.stock st) σ-
        t.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e))) :=
  ⟨fun _ h=>read _ (B.path_tuple_board_mem S W one h),
    fun y _ h=>read _ (B.path_tuple_source_mem S W one y h)⟩

end BHPT.AtomPrep.PinMerge.PublicBulk
