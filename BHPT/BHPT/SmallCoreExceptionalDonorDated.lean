module
public import BHPT.SmallCoreExceptionalDonorOriginal
public import BHPT.SmallCoreSpreadChildren
public import BHPT.SmallCoreExceptionalAssistedOutsideRate

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.DonorMeters
open Assisted DiffuseOwner SiteInventory ExceptionalSpread Regular.Layout.SpreadMarch
variable {w : Nat} {T : Tree} {G H J : Graph w} {old extra full : List (Fin T.order)}

/-- Preserve dated original invoices when the final frame extends
an older prefix. The prefix is not re-charged by the later receipt. -/
theorem prepay_original_append
    (f : PartialEmbedding T.graph G full) (f₀ : PartialEmbedding T.graph H old)
    (f₁ : PartialEmbedding T.graph J extra) (W : List (Fin w)) (cost : Fin T.order→Nat)
    (span : full.Perm (extra++old))
    (prior : ∀ u∈old,f.image u=f₀.image u) (new : ∀ u∈extra,f.image u=f₁.image u) :
    (prepay f W cost).Perm (prepay f₁ W cost++prepay f₀ W cost) := by
  unfold prepay
  apply ((span.filter _).map _).trans
  rw [List.filter_append,List.map_append]
  apply List.Perm.of_eq
  have identify (S : List (Fin T.order)) (loc : Fin T.order→Fin w)
      (stable : ∀ u∈S,f.image u=loc u) :
      (S.filter (fun u=>decide (f.image u∈W))).map (fun u=>(f.image u,cost u))=
      (S.filter (fun u=>decide (loc u∈W))).map (fun u=>(loc u,cost u)) := by
    have filt : S.filter (fun u=>decide (f.image u∈W))=S.filter (fun u=>decide (loc u∈W)) :=
      List.filter_congr (fun u um=>by rw [stable u um])
    rw [filt]
    exact List.map_congr_left (fun u um => by rw [stable u (List.mem_filter.mp um).1])
  rw [identify extra f₁.image new,identify old f₀.image prior]

theorem dated_donor_invoice
    (f : PartialEmbedding T.graph G full) (prior : PartialEmbedding T.graph H old)
    (next : PartialEmbedding T.graph J extra) (W : List (Fin w))
    (root : Fin T.order) (selected aux spread : List (Fin T.order))
    (cover : full.Perm (extra++old))
    (h₀ : ∀ u∈old,f.image u=prior.image u) (h₁ : ∀ u∈extra,f.image u=next.image u) :
    let A := originalDonors f W root selected aux spread
    let B := (originalDonors next W root selected aux spread).append
      (originalDonors prior W root selected aux spread)
    A.incidences.Perm B.incidences ∧ A.selectedChildren.Perm B.selectedChildren ∧
      A.spreadChildren.Perm B.spreadChildren :=
  ⟨prepay_original_append f prior next W _ cover h₀ h₁,
   prepay_original_append f prior next W _ cover h₀ h₁,
   prepay_original_append f prior next W _ cover h₀ h₁⟩

private theorem fee_by_member (L : List (Fin w×Nat)) (k : Fin w×Nat) (mem : k∈L) :
    k.2≤mass L (fun r=>if r=k then r.2 else 0) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons r R ih =>
    rcases List.mem_cons.mp mem with e|rr
    · subst r; simp [mass]
    · have a := ih rr
      change k.snd≤(if r=k then r.2 else 0)+mass R _
      omega

/-- Each actually rejected original child can use only the debt of
its rooted parent, not the separate budget of another donor. -/
theorem lost_children_at_donor (f : PartialEmbedding T.graph G live) (W : List (Fin w))
    (root : Fin T.order) (selected missing : List (Fin T.order)) (missingND : missing.Nodup)
    (parent : Fin T.order→Fin T.order)
    (valid : ∀ u∈missing,parent u∈live ∧ u∈due T root selected (parent u))
    (y : Fin w) (yw : y∈W) :
    mass (bucket missing (fun u=>f.image (parent u)) y) (tipCount T)≤
      forestLoad (prepay f W (childFee T root selected)) y := by
  let L := bucket missing (fun u=>f.image (parent u)) y
  by_cases empty : L=[]
  · change mass L _≤_; simp [empty,mass]
  obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil L empty
  have src := valid u (List.mem_filter.mp um).1
  have name : f.image (parent u)=y := of_decide_eq_true (List.mem_filter.mp um).2
  have arr : L⊆due T root selected (parent u) := by
    intro a am
    have yes := List.mem_filter.mp am
    have track := valid a yes.1
    have eq := f.injectiveOn track.1 src.1 ((of_decide_eq_true yes.2).trans name.symm)
    exact eq ▸ track.2
  have h := mass_sub (missingND.filter _) ((children_nd T root [] (parent u)).filter _) arr (tipCount T)
  have row : (f.image (parent u),childFee T root selected (parent u))∈prepay f W (childFee T root selected) :=
    List.mem_map.mpr ⟨parent u,List.mem_filter.mpr ⟨src.1,decide_eq_true (name.symm ▸ yw)⟩,rfl⟩
  have p : childFee T root selected (parent u)≤forestLoad (prepay f W (childFee T root selected)) y := by
    let loss := prepay f W (childFee T root selected)
    have s := DegreeLedger.sum_map_le loss
      (fun r=> if r=(f.image (parent u),childFee T root selected (parent u)) then r.2 else 0)
      (fun r=> if r.1=y then r.2 else 0) (fun r _=>by
        split
        · rename_i eq
          simp [eq,name]
        · exact Nat.zero_le _)
    exact Nat.le_trans (fee_by_member loss (f.image (parent u),childFee T root selected (parent u)) row) s
  exact Nat.le_trans h p

end BHPT.SmallCore.ExceptionalSelected.DonorMeters
