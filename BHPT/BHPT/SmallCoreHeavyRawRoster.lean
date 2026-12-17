module
public import BHPT.SmallCoreHeavyProfile
public import BHPT.SmallCoreDiffuseClass

@[expose] public section

/-! The canonical concentrated-block roster of VL §§1–1.1.
Take exactly the original core sites of weight at least θn and sort
them by decreasing weight, breaking ties by original vertex number. -/
namespace BHPT.SmallCore.Heavy
open SafePairs DiffuseOwner BlockEligibility.Weighted.Hybrid.TinyTape
variable {b r n : Nat} {F : Family b}

def heavyCandidates (T : Tree) (θ : Rat) (n : Nat) : List (Fin T.order) :=
  T.coreLabels.filter (fun x => decide (θ*(n:Rat)≤(tipCount T x:Rat)))

def beforeHeavy (T : Tree) (x y : Fin T.order) : Prop :=
  tipCount T y<tipCount T x ∨ (tipCount T y=tipCount T x ∧ x.val≤y.val)

instance (T : Tree) (x y : Fin T.order) : Decidable (beforeHeavy T x y) := by
  unfold beforeHeavy
  infer_instance

def heavyList (T : Tree) (θ : Rat) (n : Nat) : List (Fin T.order) :=
  (heavyCandidates T θ n).mergeSort (fun x y => decide (beforeHeavy T x y))

theorem heavy_list_perm (T : Tree) (θ : Rat) (n : Nat) :
    (heavyList T θ n).Perm (heavyCandidates T θ n) :=
  List.mergeSort_perm _ _

theorem heavy_list_mem (T : Tree) (θ : Rat) (n : Nat) (x : Fin T.order) :
    x∈heavyList T θ n ↔ x∈T.coreLabels ∧ θ*(n:Rat)≤(tipCount T x:Rat) := by
  rw [(heavy_list_perm T θ n).mem_iff]
  simp [heavyCandidates]

theorem heavy_list_nodup (T : Tree) (θ : Rat) (n : Nat) : (heavyList T θ n).Nodup :=
  (heavy_list_perm T θ n).symm.nodup (((List.nodup_finRange _).filter _).filter _)

theorem heavy_list_ordered (T : Tree) (θ : Rat) (n : Nat) :
    (heavyList T θ n).Pairwise (beforeHeavy T) := by
  let comp (x y : Fin T.order) := decide (beforeHeavy T x y)
  have h := List.pairwise_mergeSort (le:=comp)
    (fun a b c ab bc => decide_eq_true (show beforeHeavy T a c from by
      have p : beforeHeavy T a b := of_decide_eq_true ab
      have q : beforeHeavy T b c := of_decide_eq_true bc
      unfold beforeHeavy at *
      omega))
    (fun a b => by
      show (decide (beforeHeavy T a b) || decide (beforeHeavy T b a)) = true
      have p : beforeHeavy T a b ∨ beforeHeavy T b a := by unfold beforeHeavy; omega
      rcases p with p | p <;> simp [p])
    (heavyCandidates T θ n)
  exact h.imp (fun e => of_decide_eq_true e)

private theorem total_tips_le_size (T : Tree) (enough : 2≤T.size) :
    rowMass T.coreLabels (fun x => (tipCount T x:Rat))≤(T.size:Rat) := by
  rw [rowMass_nat]
  have p := tip_partition T enough
  exact Rat.natCast_le_natCast.mpr (by omega)

theorem heavy_count_mass (T : Tree) (θ : Rat) (n : Nat) (enough : 2≤T.size) :
    θ*(n:Rat)*((heavyList T θ n).length:Rat)≤(T.size:Rat) := by
  have low := rowMass_le (heavyList T θ n) (fun _ => θ*(n:Rat))
    (fun x => (tipCount T x:Rat)) (fun x xm => ((heavy_list_mem T θ n x).mp xm).2)
  rw [rowMass_const,rowMass_perm (heavy_list_perm T θ n),heavyCandidates,rowMass_filter] at low
  exact Rat.le_trans low (Rat.le_trans
    (rowMass_le _ _ (fun x => (tipCount T x:Rat)) (fun x _ => by
      split
      · exact Rat.le_refl
      · exact Rat.natCast_nonneg))
    (total_tips_le_size T enough))

theorem heavy_count_le (T : Tree) (θ : Rat) (n : Nat) (n0 : 0<n) (θ0 : 0<θ)
    (enough : 2≤T.size) (upper : T.size≤2*n) :
    ((heavyList T θ n).length:Rat)≤2/θ := by
  have p := heavy_count_mass T θ n enough
  have hi := Rat.natCast_le_natCast.mpr upper
  push_cast at hi
  have q := Rat.le_trans p hi
  rw [show θ*(n:Rat)*((heavyList T θ n).length:Rat)=
    (θ*((heavyList T θ n).length:Rat))*(n:Rat) by
      rw [Rat.mul_assoc,Rat.mul_comm (n:Rat),←Rat.mul_assoc]] at q
  have q' := Rat.le_of_mul_le_mul_right q (Rat.natCast_pos.mpr n0)
  apply Rat.le_of_mul_le_mul_right _ θ0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt θ0),Rat.mul_comm]
  exact q'

/-- The selected sites are exactly the canonical list; the exponent
bound for the offsets is supplied separately by the block order. -/
def rawRoster (F : Family b) (θ : Rat) (n : Nat) (r : Nat)
    (exactCount : ∀ i,(heavyList (F i) θ n).length=r) : Roster F r where
  count _ := r
  bounded _ := Nat.le_refl _
  site i j := (heavyList (F i) θ n).get (Fin.cast (exactCount i).symm j)
  siteInj i {j k} same := by
    apply Fin.ext
    exact (heavy_list_nodup (F i) θ n).eq_of_getElem_eq
      (Fin.cast (exactCount i).symm j).isLt (Fin.cast (exactCount i).symm k).isLt same

namespace Raw
variable (F : Family b) (θ : Rat) (n r : Nat) (count : ∀ i,(heavyList (F i) θ n).length=r)

theorem selected_eq (i : Fin b) :
    (rawRoster F θ n r count).selected i=heavyList (F i) θ n := by
  apply List.ext_getElem
  · simp [Roster.selected,rawRoster,count i]
  · intro j a c
    simp [Roster.selected,rawRoster]

theorem not_selected_small (i : Fin b) (x : Fin (F i).order)
    (core : x∈(F i).coreLabels) (miss : x∉(rawRoster F θ n r count).selected i) :
    (tipCount (F i) x:Rat)<θ*(n:Rat) := by
  apply Rat.not_le.mp
  intro atLeast
  exact miss ((selected_eq F θ n r count i).symm ▸
    (heavy_list_mem (F i) θ n x).mpr ⟨core,atLeast⟩)

include count in
theorem heavy_count_bound (i : Fin b) (n0 : 0<n) (θ0 : 0<θ)
    (enough : 2≤(F i).size) (upper : (F i).size≤2*n) : (r:Rat)≤2/θ := by
  simpa only [count i] using heavy_count_le (F i) θ n n0 θ0 enough upper

def weight (i : Fin b) (j : Fin r) : Nat :=
  tipCount (F i) ((rawRoster F θ n r count).site i j)

theorem rank_zero_greatest (i : Fin b) (pos : 0<r) (j : Fin r) :
    weight F θ n r count i j≤weight F θ n r count i ⟨0,pos⟩ := by
  by_cases small : j.val=0
  · have eq : j=(⟨0,pos⟩ : Fin r) := Fin.ext small
    subst j
    exact Nat.le_refl _
  have jt : 0<j.val := by omega
  have h0 : 0<(heavyList (F i) θ n).length := by rwa [count i]
  have hj : j.val<(heavyList (F i) θ n).length := by rw [count i]; exact j.isLt
  have p := List.Pairwise.rel_getElem_of_lt h0 hj (heavy_list_ordered (F i) θ n) jt
  change weight F θ n r count i j<weight F θ n r count i ⟨0,pos⟩ ∨
    (weight F θ n r count i j=weight F θ n r count i ⟨0,pos⟩ ∧ _) at p
  omega

theorem primary_greater (i : Fin b) (ρ : Rat) (θρ : θ≤ρ)
    (concentrated : ∃ x∈(F i).coreLabels, ρ*(n:Rat)<(tipCount (F i) x:Rat)) :
    ∃ pos : 0<r, ρ*(n:Rat)<(weight F θ n r count i ⟨0,pos⟩:Rat) := by
  obtain ⟨u,uc,wide⟩ := concentrated
  have hh : u∈heavyList (F i) θ n := (heavy_list_mem _ _ _ _).mpr
    ⟨uc,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right θρ Rat.natCast_nonneg) (Rat.le_of_lt wide)⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hh
  let k : Fin r := Fin.cast (count i) j
  have eq : (rawRoster F θ n r count).site i k=u := by
    simpa [rawRoster,k] using hj
  have pos := Nat.zero_lt_of_lt k.isLt
  refine ⟨pos,?_⟩
  have top := Rat.natCast_le_natCast.mpr (rank_zero_greatest F θ n r count i pos k)
  change (tipCount (F i) ((rawRoster F θ n r count).site i k):Rat)≤_ at top
  rw [eq] at top
  grind

theorem primary_home (size : 2^r≤b) (i : Fin b) (pos : 0<r) :
    (rawRoster F θ n r count).actualImage size i ((rawRoster F θ n r count).site i ⟨0,pos⟩)=i := by
  rw [Roster.actualImage_site]
  exact translate_zero size i pos

end Raw
end BHPT.SmallCore.Heavy
