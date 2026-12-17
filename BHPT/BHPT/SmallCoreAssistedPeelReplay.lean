module
public import BHPT.SmallCoreAssistedPeelNative

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable {A : Fin (m+1+p)→Tree} {P L U : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}

/-- Every peel step is replayed directly on the native Earlier ledger
with its immutable actual original partial embedding. The whole
survivor panel remains fresh at the end, and the real debit has exactly
the declared original peel edges. -/
theorem EarlyRun.replay_peel {previous : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits previous)
    (peel : PeelRun A P L U E)
    (distinct : (L++P).Nodup)
    (outer : (L++P)⊆Z.outerLabels)
    (clear : ∀ e∈Z.internalDebits++previous,¬onPanel (L++P) e) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (previous++E) ∧ ∀ e∈Z.internalDebits++next,¬onPanel (U++P) e := by
  induction peel generalizing previous with
  | stop closed =>
    exact ⟨previous,⟨run⟩,by simp,clear⟩
  | @remove L U E x xm S enough tail ih =>
    have short : L.erase x++P⊆L++P := List.Sublist.subset (List.erase_sublist.append_right P)
    have apart : x∉L.erase x++P := by
      intro h
      rcases List.mem_append.mp h with active|passive
      · exact ((List.nodup_append.mp distinct).1.mem_erase_iff.mp active).1 rfl
      · exact (List.nodup_append.mp distinct).2.2 x xm x passive rfl
    have receipt := S.original_edges_exact apart
    have on (e : Edge (m+1+p)) (h : e∈S.paid) :
        onPanel (L++P) e ∧ ¬onPanel (L.erase x++P) e := by
      obtain ⟨ex,y,yh,ey⟩ := S.atOwner e h
      have now : x∈L++P := List.mem_append_left _ xm
      have head := short yh
      constructor
      · unfold onPanel
        have hNe : x≠y := fun eq => apart (eq ▸ yh)
        unfold endpoint at ex ey
        grind
      · intro loc
        exact ex.elim (fun a => apart (a.symm ▸ loc.1)) (fun a => apart (a.symm ▸ loc.2))
    have fresh : S.embed.payment (fun _ => true)⊆
        (debitForest Z.hostGraph (Z.internalDebits++previous)).edges := by
      intro e h
      exact mem_debitForest.mpr ⟨Edge.mem_complete _,fun paid =>
        clear e paid (on e (receipt.mem_iff.mp h)).1⟩
    let loc := S.embed.rehostPaid fresh
    have footprint : Z.EarlyFootprint (S.root::S.tips) loc.image := by
      refine .outer (fun u h => ?_)
      change S.embed.image u∈Z.outerLabels
      rcases List.mem_cons.mp h with rfl|tip
      · exact S.placed.symm ▸ outer (List.mem_append_left _ xm)
      · exact outer (short (S.tip_image u tip))
    let updated := previous++loc.payment (fun _ => true)
    have advanced : Z.EarlyRun Z.hostGraph Z.internalDebits updated := .add _ run _ _ loc _ footprint
    have remains : ∀ e∈Z.internalDebits++updated,¬onPanel (L.erase x++P) e := by
      intro e h er
      have h' := List.mem_append.mp (show e∈(Z.internalDebits++previous)++loc.payment (fun _ => true) from
        by simpa only [updated,List.append_assoc] using h)
      rcases h' with old|one
      · exact clear e old ⟨short er.1,short er.2⟩
      · exact (on e (receipt.mem_iff.mp one)).2 er
    obtain ⟨next,native,perm,fresh⟩ := ih advanced
      (distinct.sublist (List.erase_sublist.append_right P)) (fun _ h => outer (short h)) remains
    refine ⟨next,native,perm.trans ?_,fresh⟩
    unfold updated
    rw [←List.append_assoc]
    exact (receipt.append_left previous).append_right E

end BHPT.SmallCore.Regular.Layout
