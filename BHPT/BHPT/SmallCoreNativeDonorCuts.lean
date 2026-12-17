module
public import BHPT.SmallCoreNativeDonorFence
public import BHPT.SmallCoreExceptionalCutOwner

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding
variable {w : Nat} {T : Tree} {H J : Graph w} {old live : List (Fin T.order)}

/-- A concrete suffix receipt, rather than the whole bill, suffices
for the same original donor fence. -/
theorem donor_fence_from_suffix (f : PartialEmbedding T.graph H old)
    (q : PartialEmbedding T.graph J live) (W : List (Fin w)) {extra : List (Edge w)}
    (keep : ∀ u∈old,q.image u=f.image u)
    (paid : (q.payment (resumeOwner old)).Perm extra)
    (off : ∀ e∈extra,e.low∉W ∧ e.high∉W) (prior : f.DonorCoreFence W) :
    q.DonorCoreFence W := by
  intro s hit
  have info := mem_ownedSource.mp s.property
  by_cases both : s.val.low∈old ∧ s.val.high∈old
  · let r : OwnedSource T.graph old (fun _=>true) :=
      ⟨s.val,mem_ownedSource.mpr ⟨info.1,both.1,both.2,rfl⟩⟩
    have same : q.transport s=f.transport r := by
      unfold transport
      change Edge.ofDistinct (q.image s.val.low) (q.image s.val.high) _ =
        Edge.ofDistinct (f.image s.val.low) (f.image s.val.high) _
      congr 1
      · exact keep _ both.1
      · exact keep _ both.2
    exact prior r (same ▸ hit)
  · let r : OwnedSource T.graph live (resumeOwner old) :=
      ⟨s.val,mem_ownedSource.mpr ⟨info.1,info.2.1,info.2.2.1,by simp [resumeOwner,both]⟩⟩
    have mem : q.transport s∈q.payment (resumeOwner old) :=
      List.mem_map.mpr ⟨r,List.mem_attach _ _,rfl⟩
    have no := off _ (paid.mem_iff.mp mem)
    exact (hit.elim no.1 no.2).elim
end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.ExceptionalCyclic
open Assisted PartialEmbedding
variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
  {f : PartialEmbedding T.graph H old} {head : Fin p→Fin w}
  {site : Fin J→Fin T.order} {jp : 0<J} (R : OriginalCyclicReceipt (A:=A) f head site jp)

/-- Both cyclic and spread use this exact original passive-cut receipt.
The certified new tip parents and the fact that both cut shores avoid
W carry the two source invariants to the same extended map. -/
theorem OriginalCyclicReceipt.source_fences (W : List (Fin w))
    (live : ∀ j,site j∈old) (centers : ∀ j,f.image (site j)∉W)
    (heads : ∀ j,head j∉W) (prior : f.DonorCoreFence W)
    (parents : OriginalTipParents T old) :
    R.out.DonorCoreFence W ∧
      OriginalTipParents T (old++(List.finRange p).map R.leaf) := by
  constructor
  · apply donor_fence_from_suffix f R.out W R.extendsOld (R.suffix_payment_exact live) _ prior
    intro e em
    obtain ⟨h,c,a⟩ := (R.exactEdges e).mp em
    have ne : f.image (site (phase jp h))≠head h := by
      intro eq
      have lc : site (phase jp h)∈old++(List.finRange p).map R.leaf := List.mem_append_left _ (live _)
      have la : R.leaf h∈old++(List.finRange p).map R.leaf :=
        List.mem_append_right _ (List.mem_map.mpr ⟨h,List.mem_finRange _,rfl⟩)
      have same := R.out.injectiveOn lc la ((R.extendsOld _ (live _)).trans (eq.trans (R.assigned h).symm))
      exact R.new h (same ▸ live _)
    have cp := centers (phase jp h)
    have hp := heads h
    rcases c with c|c <;> rcases a with a|a
    · exact (ne (c.trans a.symm)).elim
    · exact ⟨c ▸ cp,a ▸ hp⟩
    · exact ⟨a ▸ hp,c ▸ cp⟩
    · exact (ne (c.trans a.symm)).elim
  · intro u um no
    rcases List.mem_append.mp um with base|added
    · obtain ⟨r,rm,tip⟩ := parents u base no
      exact ⟨r,List.mem_append_left _ rm,tip⟩
    · obtain ⟨h,_,rfl⟩ := List.mem_map.mp added
      exact ⟨_,List.mem_append_left _ (live _),R.parent h⟩
end BHPT.SmallCore.ExceptionalCyclic

namespace BHPT.SmallCore.Assisted
open PartialEmbedding
variable {T : Tree} {H : Graph w} {old extra : List (Fin T.order)}
  {f : PartialEmbedding T.graph H old} {F : DirectedSystem w}
  {out : PartialEmbedding T.graph H (old++extra)} (P : PaidOriginal f F extra out)

/-- Guarded original leaf invoices preserve both source invariants.
Both shores of the new leaf edges are derived from the literal
original rows, irrespective of their internal orientation. -/
theorem PaidOriginal.source_fences (W : List (Fin w))
    (keep : ∀ u∈old,out.image u=f.image u)
    (nl : noLoops F) (nd : (orientedDebit F nl).Nodup)
    (fresh : ∀ e∈orientedDebit F nl,e∉f.payment (fun _=>true))
    (scope : ∀ r∈P.rows,f.image r.1.1∉W ∧ r.2∉W)
    (prior : f.DonorCoreFence W) (parents : OriginalTipParents T old) :
    out.DonorCoreFence W ∧ OriginalTipParents T (old++extra) := by
  refine ⟨?_,P.retains_tip_parents parents⟩
  apply donor_fence_of_invoice f out W keep (fun _ h=>List.mem_append_left _ h)
    (P.exact_payment keep nl nd fresh) _ prior
  intro e em
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp em
  have source : pair.val∈directed f P.rows := P.orientation ▸ pair.property
  obtain ⟨r,rm,eq⟩ := List.mem_map.mp source
  have both := scope r rm
  have first : pair.val.1∉W := (congrArg Prod.fst eq) ▸ both.1
  have second : pair.val.2∉W := (congrArg Prod.snd eq) ▸ both.2
  change (Edge.ofDistinct pair.val.1 pair.val.2 _).low∉W ∧
    (Edge.ofDistinct pair.val.1 pair.val.2 _).high∉W
  unfold Edge.ofDistinct
  split
  · exact ⟨first,second⟩
  · exact ⟨second,first⟩
end BHPT.SmallCore.Assisted
