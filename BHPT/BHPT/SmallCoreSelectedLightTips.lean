module
public import BHPT.SmallCoreExceptionalLightCompletion
public import BHPT.SmallCoreExceptionalLightGuard

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner Regular.Layout.SpreadMarch

theorem prepay_eq_tipCharge {T : Tree} {H : Graph w} {live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H live) (S : List (Fin w))
    (full : live.Perm T.coreLabels) : (prepay f S (tipCount T)).Perm (tipCharge f S) := by
  unfold prepay tipCharge
  exact (full.filter _).map _

theorem prepay_eq_tipChargeOn {T : Tree} {H : Graph w} {live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H live) (S : List (Fin w))
    (nd : live.Nodup) (core : live⊆T.coreLabels) :
    (prepay f S (tipCount T)).Perm (tipChargeOn f S) := by
  unfold prepay tipChargeOn
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (nd.filter _) ((List.nodup_finRange _).filter _ |>.filter _)).mpr
  intro u
  constructor
  · intro h
    obtain ⟨hl,hs⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨core hl,decide_eq_true ⟨hl,of_decide_eq_true hs⟩⟩
  · intro h
    have hs : u∈live ∧ f.image u∈S := of_decide_eq_true (List.mem_filter.mp h).2
    exact List.mem_filter.mpr ⟨hs.1,decide_eq_true hs.2⟩
end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster.NativeGuard
open Assisted DiffuseOwner ExceptionalSelected Regular.Layout.SpreadMarch
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} (A : Z.HeavyDateRoster trees) {C : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))}
  {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
  {back : List (Edge (m+1+p))} {tariffs : GuardTariffs}
  {heads : Fin (m+1+p)→Nat} {slope : Nat}
  {degs tips : List (Fin (m+1+p)×Nat)}
  {i : Fin t} {I : List (Fin t)} {S : Z.LightWorld (t:=t)}
  {pairs : HeavyPairBook t (Fin (m+1+p))}

/-- The two metering views charge precisely the same newly embedded
original donor vertices; old sites are not debited a second time. -/
theorem light_tip_delta
    {qBan wBan : List (Fin (m+1+p))}
    {K : HeavyDatedJob.LightChoice Z (jobs Z A C i) S.history Q W qBan wBan}
    (B : K.Payment) :
    (prepay ((S.postNative Z (jobs Z A C) pairs i B).suffix Z) W (tipCount (trees i))).Perm B.newTips := by
  let post := S.postNative Z (jobs Z A C) pairs i B
  let J := jobs Z A C i
  let full := (post.suffix_invoice Z W (tipCount (trees i))).symm.trans
    (prepay_eq_tipCharge _ _ J.fullCore)
  have nd : J.old.Nodup := by
    have all := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
    exact (List.nodup_append.mp all).2.1
  have fromOld := prepay_eq_tipChargeOn J.seed W nd
    (fun _ h=>J.fullCore.mem_iff.mp (J.oldInFull Z h))
  have toNew := B.exact_tips.trans (List.Perm.of_eq (tipChargeOn_exact _ _ J.fullCore.symm.subset))
  exact (List.perm_append_right_iff (tipChargeOn J.seed W)).mp
    ((fromOld.append_left _).symm.trans (full.trans toNew.symm))

/-- The native guard and the light tape use the same original donor
tip bills. This is preserved on every possible light choice, not
only on the concentrated trace ultimately chosen. -/
theorem advanceLightExact
    (H : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariffs heads slope degs tips
      (i::I) (S.carrier Z pairs))
    (start : H.tipBook.Perm S.invoice)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    {K : HeavyDatedJob.LightChoice Z (jobs Z A C i) S.history Q W [] (H.mask Z A size)}
    (B : K.Payment)
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariffs.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariffs.tipBump) :
    ∃ V : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariffs heads slope degs tips I
      ((S.advance Z (jobs Z A C) i B).carrier Z pairs),V.tipBook.Perm (S.advance Z (jobs Z A C) i B).invoice := by
  let post := S.postNative Z (jobs Z A C) pairs i B
  obtain ⟨V,_,exact,_⟩ := advanceOriginalAll Z A H fresh off size post (.refl _) degreeRoom tipRoom
  refine ⟨V,?_⟩
  rw [exact]
  exact (light_tip_delta Z A (pairs:=pairs) B).append start

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster.NativeGuard
