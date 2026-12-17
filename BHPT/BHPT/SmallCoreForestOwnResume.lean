module
public import BHPT.SmallCoreForestPay

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding

variable {G : Graph v} {H : Graph w} {P L : List (Fin v)}

/-- Reopen this guest's induced-prefix payments for the sole purpose
of carrying its partial map. These edges are not spendable for any
new original edge since the old images stay occupied. -/
def ownResidual (E : List (Edge w)) (f : PartialEmbedding G H P) : Graph w :=
  debitForest H (E.filter (fun e => !decide (e∈f.payment (fun _ => true))))

def reopenOwn (E : List (Edge w)) (f : PartialEmbedding G H P) :
    PartialEmbedding G (f.ownResidual E) P where
  image := f.image
  injectiveOn := f.injectiveOn
  adjacent := by
    intro x y xp yp adj
    obtain ⟨e,em,same⟩ := adj
    have both : e.low∈P ∧ e.high∈P := by
      rcases same with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨a ▸ xp,b ▸ yp⟩
      · exact ⟨b ▸ yp,a ▸ xp⟩
    let e' : OwnedSource G P (fun _ => true) :=
      ⟨e,mem_ownedSource.mpr ⟨em,both.1,both.2,rfl⟩⟩
    have inPay : f.transport e'∈f.payment (fun _ => true) :=
      List.mem_map.mpr ⟨e',List.mem_attach _ _,rfl⟩
    have left : f.transport e'∈(f.ownResidual E).edges := by
      apply mem_debitForest.mpr
      refine ⟨f.transport_mem e',?_⟩
      simp [inPay]
    refine ⟨f.transport e',left,?_⟩
    rcases same with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases f.transport_ends e' with ⟨c,d⟩|⟨c,d⟩
    · exact Or.inl ⟨(c.trans (congrArg f.image a.symm)).symm,(d.trans (congrArg f.image b.symm)).symm⟩
    · exact Or.inr ⟨(c.trans (congrArg f.image a.symm)).symm,(d.trans (congrArg f.image b.symm)).symm⟩
    · exact Or.inr ⟨(d.trans (congrArg f.image a.symm)).symm,(c.trans (congrArg f.image b.symm)).symm⟩
    · exact Or.inl ⟨(d.trans (congrArg f.image a.symm)).symm,(c.trans (congrArg f.image b.symm)).symm⟩

def resumeOwner (P : List (Fin v)) (e : Edge v) : Bool :=
  !(decide (e.low∈P ∧ e.high∈P))

/-- The filled suffix pays only genuinely new original edges, and
those new payments are disjoint from the complete global earlier
ledger, even though the local continuation could read its own
already-represented core edges. -/
theorem resume_replays_fresh (E : List (Edge w)) (f : PartialEmbedding G H P)
    (g : PartialEmbedding G (f.ownResidual E) L) (keep : ∀ u∈P,g.image u=f.image u)
    (sub : P⊆L) (nd : E.Nodup) :
    (E++g.payment (resumeOwner P)).Nodup := by
  refine List.nodup_append.mpr ⟨nd,g.payment_nodup _,?_⟩
  intro a am b bm eq
  subst b
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp bm
  have paid := g.transport_mem e
  have old : g.transport e∈f.payment (fun _ => true) := by
    by_cases h : g.transport e∈f.payment (fun _ => true)
    · exact h
    · exact False.elim ((mem_debitForest.mp paid).2 (List.mem_filter.mpr ⟨am,by simp [h]⟩))
  obtain ⟨l,_,same⟩ := List.mem_map.mp old
  have eInfo := mem_ownedSource.mp e.property
  have lInfo := mem_ownedSource.mp l.property
  have ends : e.val.low∈P ∧ e.val.high∈P := by
    have low := congrArg Edge.low same
    have hi := congrArg Edge.high same
    have proveIn (z : Fin v) (zm : z∈L) (x : Fin v) (xm : x∈P) (im : f.image x=g.image z) :
        z∈P := (g.injectiveOn (sub xm) zm ((keep _ xm).trans im)) ▸ xm
    rcases f.transport_ends l with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;>
      rcases g.transport_ends e with ⟨b₁,b₂⟩|⟨b₁,b₂⟩
    · exact ⟨proveIn _ eInfo.2.1 _ lInfo.2.1 (a₁.symm.trans (low.trans b₁)),
        proveIn _ eInfo.2.2.1 _ lInfo.2.2.1 (a₂.symm.trans (hi.trans b₂))⟩
    · exact ⟨proveIn _ eInfo.2.1 _ lInfo.2.2.1 (a₂.symm.trans (hi.trans b₁)),
        proveIn _ eInfo.2.2.1 _ lInfo.2.1 (a₁.symm.trans (low.trans b₂))⟩
    · exact ⟨proveIn _ eInfo.2.1 _ lInfo.2.2.1 (a₂.symm.trans (low.trans b₁)),
        proveIn _ eInfo.2.2.1 _ lInfo.2.1 (a₁.symm.trans (hi.trans b₂))⟩
    · exact ⟨proveIn _ eInfo.2.1 _ lInfo.2.1 (a₁.symm.trans (hi.trans b₁)),
        proveIn _ eInfo.2.2.1 _ lInfo.2.2.1 (a₂.symm.trans (low.trans b₂))⟩
  have bad := eInfo.2.2.2
  simp [resumeOwner,ends] at bad

end BHPT.SmallCore.PartialEmbedding
