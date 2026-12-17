module
public import BHPT.SmallCoreExceptionalDonorOriginal
public import BHPT.SmallCoreAssistedLargeJobs

@[expose] public section

namespace BHPT.SmallCore.Assisted.LargeGuest
open DiffuseOwner ExceptionalSelected DonorMeters Regular.Layout.SpreadMarch
variable {w p K n b q z : Nat} {A : Fin w→Tree}
  (j : LargeGuest A p K n b q z)

/-- Every original auxiliary contributes to the same conservative
incidence ledger, including guards and centers on passive labels.
Only the selected original children incur a leaf-weight fee here. -/
def donorAux := j.source.fixed++j.source.main.centers

noncomputable def donorBill {H : Graph w}
    (f : PartialEmbedding (A j.id).graph H (finalLive j.source.fixed j.source.steps))
    (W : List (Fin w)) : DonorMeters w :=
  originalDonors f W j.source.main.root j.source.selected j.donorAux []

theorem selected_nd : j.source.selected.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp
    (show (j.source.fixed++(j.source.main.centers++j.source.selected)).Nodup from j.source.distinct)).2.1).2.1

theorem donor_roster : j.source.selected++j.donorAux⊆j.eligible.roster := by
  intro u um
  apply j.source.source
  change u∈j.source.fixed++(j.source.main.centers++j.source.selected)
  rw [←List.append_assoc]
  exact List.perm_append_comm.mem_iff.mp um

theorem donor_list_bounds (Kbig : 10^20≤K) (qsmall : q≤9*z) (psmall : p≤8*z)
    (npos : 0<n) (tiny : 10^20*b≤n) :
    (j.source.selected++j.donorAux).length≤z/10000000000 ∧
    10000000000*mass (j.source.selected++j.donorAux) (A j.id).coreGraph.degree≤z := by
  let L := j.source.selected++j.donorAux
  have tip : mass L (tipCount (A j.id))≤10^8*z := by
    unfold L donorAux
    rw [mass_append_exact,show j.source.fixed++j.source.main.centers=
      j.source.outside::j.source.main.g₀::j.source.main.g₁::j.source.main.centers from rfl]
    change mass j.source.selected (tipCount (A j.id))+
      (tipCount (A j.id) j.source.outside+
        mass (j.source.main.g₀::j.source.main.g₁::j.source.main.centers) (tipCount (A j.id)))≤_
    have a := j.source.selectedWeight.2
    have b := j.source.outsideStock.2
    have c := j.source.main.raw
    omega
  have cells := DegreeLedger.sum_map_le L (fun _ => 10^20)
    (tipCount (A j.id)) (fun u um => Nat.le_trans Kbig (j.eligible.bounds u (j.donor_roster um)).1)
  rw [show (L.map (fun _ => (10:Nat)^20)).sum=10^20*L.length by
    change mass L (fun _ => (10:Nat)^20)=_
    rw [mass_const,Nat.mul_comm]] at cells
  have count : L.length≤z/10000000000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000000000)).mpr
    have ht := Nat.le_trans cells tip
    rw [show (10:Nat)^20=100000000000000000000 by decide +kernel] at ht
    omega
  have all := DegreeLedger.sum_map_le L (fun u => n*(A j.id).coreGraph.degree u)
    (fun u => (100*b)*tipCount (A j.id) u)
    (fun u um => (j.eligible.bounds u (j.donor_roster um)).2.2)
  change mass L (fun u => n*(A j.id).coreGraph.degree u)≤
    mass L (fun u => (100*b)*tipCount (A j.id) u) at all
  rw [mass_scale,mass_scale] at all
  have num : 10000000000*(100*10^8)*b≤n := Nat.le_trans
    (Nat.mul_le_mul_right _ (by decide +kernel)) tiny
  refine ⟨count,(Nat.mul_le_mul_left_iff npos).mp ?_⟩
  calc
    n*(10000000000*mass L (A j.id).coreGraph.degree) =
        10000000000*(n*mass L (A j.id).coreGraph.degree) := by ac_rfl
    _ ≤ 10000000000*((100*b)*mass L (tipCount (A j.id))) := Nat.mul_le_mul_left _ all
    _ ≤ 10000000000*((100*b)*(10^8*z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tip)
    _ = (10000000000*(100*10^8)*b)*z := by ac_rfl
    _ ≤ n*z := Nat.mul_le_mul_right _ num

theorem donor_bill_totals {H : Graph w}
    (f : PartialEmbedding (A j.id).graph H (finalLive j.source.fixed j.source.steps))
    (W : List (Fin w)) (Kbig : 10^20≤K) (qsmall : q≤9*z) (psmall : p≤8*z)
    (npos : 0<n) (tiny : 10^20*b≤n) :
    10000000000*mass (j.donorBill f W).incidences Prod.snd≤z ∧
    mass (j.donorBill f W).selectedChildren Prod.snd≤10009*z ∧
    mass (j.donorBill f W).spreadChildren Prod.snd=0 := by
  have a := original_donor_totals f W j.source.main.root j.source.selected j.donorAux []
    j.source.prefix_live_distinct j.selected_nd List.nodup_nil
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ a.1) (j.donor_list_bounds Kbig qsmall psmall npos tiny).2,?_,?_⟩
  · exact Nat.le_trans a.2.1 (by have h := j.source.selectedWeight.2;omega)
  · exact Nat.eq_zero_of_le_zero a.2.2

theorem donor_bill_record {H : Graph w}
    (f : PartialEmbedding (A j.id).graph H (finalLive j.source.fixed j.source.steps))
    (W : List (Fin w)) (B : DonorMeters w) (old : B.Caps z p)
    (Kbig : 10^20≤K) (qsmall : q≤9*z) (psmall : p≤8*z)
    (npos : 0<n) (tiny : 10^20*b≤n)
    (avoid : ∀ u∈finalLive j.source.fixed j.source.steps,f.image u∈W→f.image u∉B.ban z p) :
    ((j.donorBill f W).append B).Caps z p := by
  apply record_original B f W _ _ _ _ j.source.prefix_live_distinct old
  · intro u _ _
    exact Nat.le_trans (incidenceCost_le _ _) (j.donor_list_bounds Kbig qsmall psmall npos tiny).1
  · intro u _ _
    have h := fee_sum (live:=[u]) j.source.main.root j.source.selected (by simp) j.selected_nd
    change childFee (A j.id) j.source.main.root j.source.selected u+0≤_ at h
    have v := j.source.selectedWeight.2
    omega
  · intro u _ _
    have h : due (A j.id) j.source.main.root [] u=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v vm
      exact List.not_mem_nil (of_decide_eq_true (List.mem_filter.mp vm).2)
    simp [childFee,h,mass]
  · exact avoid
end BHPT.SmallCore.Assisted.LargeGuest
