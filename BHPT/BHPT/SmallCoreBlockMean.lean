module
public import BHPT.SmallCoreSiteSplit

@[expose] public section

/-! The regular block's mean is genuinely rational. All reservations
remain integral via one explicit floor, not an extra rounded mean. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs SampleFactorial SampleFactorial.Tickets
variable {F : Family b}

def exactMean (F : Family b) : Rat := (totalEdges F:Rat)/(b:Rat)

theorem exact_mean_total (F : Family b) (positive : 0<b) :
    b*exactMean F=(totalEdges F:Rat) := by
  unfold exactMean
  rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr positive))]

theorem exact_mean_weights (F : Family b) :
    rowMass (List.finRange b) (fun i => ((F i).size:Rat))=(totalEdges F:Rat) := by
  rw [Weighted.Hybrid.TinyTape.rowMass_nat]
  unfold mass totalEdges Series
  rw [List.finRange,List.map_ofFn]
  rfl

/-- The precise standard local factor size for a nonintegral block
mean, not the floor of an earlier integral approximation. -/
def reserveSize (t : Rat) : Nat := (((13:Rat)/20*t).floor).toNat

theorem reserve_size_lower (t : Rat) (t0 : 0≤t) :
    (reserveSize t:Rat)≤(13:Rat)/20*t := by
  let x := (13:Rat)/20*t
  have x0 := Rat.mul_nonneg (by decide +kernel : 0≤(13:Rat)/20) t0
  have f0 : 0≤x.floor := Rat.le_floor_iff.mpr (by simpa using x0)
  change ((x.floor.toNat:Nat):Rat)≤x
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  exact Rat.floor_le _

theorem reserve_size_upper (t : Rat) (t0 : 0≤t) :
    (13:Rat)/20*t<(reserveSize t:Rat)+1 := by
  let x := (13:Rat)/20*t
  have x0 := Rat.mul_nonneg (by decide +kernel : 0≤(13:Rat)/20) t0
  have f0 : 0≤x.floor := Rat.le_floor_iff.mpr (by simpa using x0)
  change x<((x.floor.toNat:Nat):Rat)+1
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0,←Rat.intCast_one,←Rat.intCast_add]
  exact Rat.lt_floor_add_one _

namespace Internal.Original

variable {Host : Graph b} (P : MultiLeaf.Frames F Host)
variable (H : Graph b) {C : TicketRows (MultiLeaf.copies P)}
  {paid : List (Copy P × Fin b)} {spent : List (Copy P)}

theorem native_internal_reserve_mean {q : Nat} {B : Rat} (B0 : 0<B)
    (L : List (TaggedParent P q B)) (tr : List (Fin b))
    (length : tr.length=L.length) (wherePlaced : realizedParent P L tr)
    (distinct : (L.map TaggedParent.original).Nodup)
    (D : C.Serial (incoming H) (List.finRange b) spent paid)
    (tag : ∀ e,C.sample e=true↔parentOf P e∈L.map TaggedParent.original)
    (A : Rat) (expand : ∀ X Y : List (Fin b),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
      (1:Rat)/5*A*(X.length:Rat)≤(originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum)
    (b2 : 2≤b) (t δ e : Rat) (t0 : 0≤t) (δ0 : 0≤δ)
    (before : (MultiLeaf.copies P).DegreeBand t e) (budget : e+(b:Rat)≤δ*t)
    (credit : 125*δ*t≤A*B) :
    (TicketRows.native_edges H D).Perm H.edges ∧
      Nonempty ((residualGraph P (paid.map Prod.fst)).Reserve (reserveSize t)) := by
  have base := residual_degree_band P H D t e before
  have band : (residualGraph P (paid.map Prod.fst)).DegreeBand t (δ*t) := by
    rcases base with ⟨left,right⟩
    constructor
    · intro i; have h := left i; constructor <;> grind
    · intro i; have h := right i; constructor <;> grind
  refine ⟨TicketRows.native_edges_exact H D,?_⟩
  exact original_reserve P B0 L tr length wherePlaced distinct _
    (internal_keeps_sample P H L D tag) A expand b2 t δ (25*δ) ((13:Rat)/20) (20*δ)
    (reserveSize t) t0 (by decide +kernel) δ0 (Rat.mul_nonneg (by decide) δ0)
    (Rat.mul_nonneg (by decide) δ0) (reserve_size_lower t t0)
    (by grind) (by grind) band (by grind)

end Internal.Original
end BHPT.SmallCore.BlockEligibility
