module
public import BHPT.SmallCoreSampleTickets
public import BHPT.SmallCoreExpansion

@[expose] public section

/-! The normalized sample weight is exactly the number of original
leaf-copy IDs. The existing balanced-expansion theorem therefore
extracts a regular factor and matchings of original leaf IDs. -/
namespace BHPT.SmallCore.SampleFactorial.Tickets
open SafePairs
variable {F : Family b} {H : Graph b} (P : MultiLeaf.Frames F H)

/-- An original sampled parent and its actual pool. The normalized
weight bound is just a numerical bound on its real leaf ledger. -/
structure TaggedParent (P : MultiLeaf.Frames F H) (p : Nat) (B : Rat) where
  original : SmallCore.Site F
  pool : Fin p
  cap : ((atParent P original).length:Rat)≤B

def tagWeight {B : Rat} (u : TaggedParent P p B) : Rat :=
  ((atParent P u.original).length:Rat)/B

def toSite {B : Rat} (B0 : 0<B) (u : TaggedParent P p B) : SampleFactorial.Site b p :=
  ⟨u.original.1,u.pool,tagWeight P u,
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr B0)),
    by
      have e : tagWeight P u*B=((atParent P u.original).length:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt B0)
      apply Rat.le_of_mul_le_mul_right _ B0
      rw [e,Rat.one_mul]
      exact u.cap⟩

def realizedParent {B : Rat} (L : List (TaggedParent P p B)) (tr : List (Fin b)) : Prop :=
  ∀ z∈L.zip tr,parentImage P z.1.original=z.2

theorem inherited_leaf_weight {B : Rat} (B0 : 0<B) (u : TaggedParent P p B) :
    (toSite P B0 u).weight*B=((atParent P u.original).length:Rat) :=
  Rat.div_mul_cancel (Rat.ne_of_gt B0)

private theorem crossing_at_parent (s : SmallCore.Site F) (X Y : List (Fin b)) :
    ((atParent P s).filter fun e => decide ((MultiLeaf.copies P).left e∈X ∧
      (MultiLeaf.copies P).right e∉Y)).length=
      if s.1∈X ∧ parentImage P s∉Y then (atParent P s).length else 0 := by
  have rewrite (e : Copy P) (inP : e∈atParent P s) :
      decide ((MultiLeaf.copies P).left e∈X ∧ (MultiLeaf.copies P).right e∉Y)=
      decide (s.1∈X ∧ parentImage P s∉Y) := by
    obtain ⟨l,r⟩ := ticket_parent_names P inP
    rw [l,r]
  rw [List.filter_congr rewrite]
  by_cases yes : s.1∈X ∧ parentImage P s∉Y <;> simp [yes]

theorem sample_crossing_exact {B : Rat} (B0 : 0<B) (L : List (TaggedParent P p B)) (tr : List (Fin b))
    (length : tr.length=L.length) (wherePlaced : realizedParent P L tr) (X Y : List (Fin b)) :
    (((sampleGraph P (L.map TaggedParent.original)).crossing X Y).length:Rat)=
      B*(originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum := by
  unfold sampleGraph
  rw [crossing_restrict]
  induction L generalizing tr with
  | nil => simp [sampleIDs,originalHits,Rat.mul_zero]
  | cons s L ih =>
    cases tr with
    | nil => simp at length
    | cons x tr =>
      have tail : tr.length=L.length := by simpa only [List.length_cons,Nat.succ.injEq] using length
      have rooted : realizedParent P L tr := fun z zm =>
        wherePlaced _ (List.mem_cons_of_mem _ zm)
      have here : parentImage P s.original=x := wherePlaced _ List.mem_cons_self
      simp only [List.map_cons,sampleIDs,List.flatMap_cons,List.filter_append,List.length_append,
        Rat.natCast_add,originalHits,List.zip_cons_cons,List.sum_cons]
      change
        (((atParent P s.original).filter (fun e => decide ((MultiLeaf.copies P).left e∈X ∧
          (MultiLeaf.copies P).right e∉Y))).length:Rat)+
          (((sampleIDs P (L.map TaggedParent.original)).filter (fun e =>
            decide ((MultiLeaf.copies P).left e∈X ∧ (MultiLeaf.copies P).right e∉Y))).length:Rat)=
        B*((if s.original.1∈X ∧ x∈complementary Y then (toSite P B0 s).weight else 0)+
          (originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum)
      rw [ih tr tail rooted,crossing_at_parent,here]
      have mm : x∈complementary Y↔x∉Y := by simp [complementary,List.mem_finRange]
      simp only [mm]
      have wt := inherited_leaf_weight P B0 s
      by_cases h : s.original.1∈X ∧ x∉Y <;> simp [h] <;> grind

theorem residual_expansion {B : Rat} (B0 : 0<B) (L : List (TaggedParent P p B)) (tr : List (Fin b))
    (length : tr.length=L.length) (wherePlaced : realizedParent P L tr)
    (distinct : (L.map TaggedParent.original).Nodup)
    (spent : List (Copy P)) (keepCopies : ∀ e∈spent,parentOf P e∉L.map TaggedParent.original)
    (A : Rat) (expand : ∀ X Y : List (Fin b),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
      (1:Rat)/5*A*(X.length:Rat)≤(originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum) :
    (residualGraph P spent).BalancedExpansion ((1:Rat)/5*A*B) := by
  intro X Y xd yd eq cap
  have F := expand X Y xd yd eq cap
  have weight := Rat.mul_le_mul_of_nonneg_left F (Rat.le_of_lt B0)
  have c := residual_crossing_ge_sample P distinct keepCopies X Y
  rw [←sample_crossing_exact P B0 L tr length wherePlaced X Y] at weight
  have v := Rat.natCast_le_natCast.mpr c
  calc
    _=B*((1:Rat)/5*A*(X.length:Rat)) := by grind
    _≤_ := weight
    _≤_ := v

theorem original_reserve {B : Rat} (B0 : 0<B) (L : List (TaggedParent P p B)) (tr : List (Fin b))
    (length : tr.length=L.length) (wherePlaced : realizedParent P L tr)
    (distinct : (L.map TaggedParent.original).Nodup)
    (spent : List (Copy P)) (unspent : ∀ e∈spent,parentOf P e∉L.map TaggedParent.original)
    (A : Rat) (expand : ∀ X Y : List (Fin b),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
      (1:Rat)/5*A*(X.length:Rat)≤(originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum)
    (b2 : 2≤b) (t δ α d z : Rat) (k : Nat)
    (t0 : 0≤t) (d1 : d≤1) (δ0 : 0≤δ) (α0 : 0≤α) (z0 : 0≤z)
    (target : (k:Rat)≤d*t) (large : 4*δ≤(1-d)*z) (small : d*z≤2*α/3-2*δ)
    (band : (residualGraph P spent).DegreeBand t (δ*t)) (credit : α*t≤(1:Rat)/5*A*B) :
    Nonempty ((residualGraph P spent).Reserve k) := by
  have full := residual_expansion P B0 L tr length wherePlaced distinct spent unspent A expand
  exact (residualGraph P spent).paper_reserve b2 t δ α d z k t0 d1 δ0 α0 z0 target large small band
    (fun X Y xd yd eq cap => Rat.le_trans (Rat.mul_le_mul_of_nonneg_right credit Rat.natCast_nonneg)
      (full X Y xd yd eq cap))

/-- Concrete paper-scale target: floor(0.65 t), with the measured
sample crossing mass paying at least 25 δ t of expansion. -/
def standardDegree (t : Nat) : Nat := (13*t)/20

theorem standard_degree_bound (t : Nat) : (standardDegree t:Rat)≤(13:Rat)/20*(t:Rat) := by
  have orig : (standardDegree t)*20≤13*t := Nat.div_mul_le_self _ _
  have h := Rat.natCast_le_natCast.mpr orig
  push_cast at h
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<20)
  grind

theorem standard_reserve {B : Rat} (B0 : 0<B) (L : List (TaggedParent P p B)) (tr : List (Fin b))
    (length : tr.length=L.length) (wherePlaced : realizedParent P L tr)
    (distinct : (L.map TaggedParent.original).Nodup)
    (spent : List (Copy P)) (unspent : ∀ e∈spent,parentOf P e∉L.map TaggedParent.original)
    (A : Rat) (expand : ∀ X Y : List (Fin b),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
      (1:Rat)/5*A*(X.length:Rat)≤(originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum)
    (b2 : 2≤b) (t : Nat) (δ : Rat) (δ0 : 0≤δ)
    (band : (residualGraph P spent).DegreeBand (t:Rat) (δ*(t:Rat)))
    (credit : 125*δ*(t:Rat)≤A*B) :
    Nonempty ((residualGraph P spent).Reserve (standardDegree t)) := by
  exact original_reserve P B0 L tr length wherePlaced distinct spent unspent A expand b2
    (t:Rat) δ (25*δ) ((13:Rat)/20) (20*δ) (standardDegree t)
    Rat.natCast_nonneg (by decide +kernel) δ0 (Rat.mul_nonneg (by decide) δ0)
    (Rat.mul_nonneg (by decide) δ0) (standard_degree_bound t) (by grind) (by grind) band (by grind)

end BHPT.SmallCore.SampleFactorial.Tickets
