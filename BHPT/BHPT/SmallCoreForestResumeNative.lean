module
public import BHPT.SmallCoreExceptionalSpreadResume
public import BHPT.SmallCoreEarlyAssistedOutside

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding
variable {G : Graph v} {P L : List (Fin v)} {w : Nat} {H : Graph w}

/-- Original edges touching only the already placed prefix stay paid.
This is a graph on the very same original vertices and names. -/
def suffixSource (G : Graph v) (P : List (Fin v)) : Graph v :=
  debitForest G (G.induce P).edges

theorem mem_suffixSource {e : Edge v} :
    e∈(suffixSource G P).edges↔e∈G.edges ∧ ¬(e.low∈P ∧ e.high∈P) := by
  rw [suffixSource,mem_debitForest,Graph.mem_induce]
  grind

/-- Reuse the completed original partial map in the actual fully
debited host, for exactly the source edges that have not been paid.
The old own edges are visible only for preserving the old vertex map;
their payment is not repeated. -/
def suffixOnNative (E : List (Edge w)) (f : PartialEmbedding G (Edge.graphComplete w) P)
    (g : PartialEmbedding G (f.ownResidual E) L)
    (keep : ∀ u∈P,g.image u=f.image u) (sub : P⊆L) (nd : E.Nodup) :
    PartialEmbedding (suffixSource G P) (debitForest (Edge.graphComplete w) E) L where
  image := g.image
  injectiveOn := g.injectiveOn
  adjacent := by
    intro u z um zm contact
    obtain ⟨e,em,ends⟩ := contact
    have build : e∈ownedSource G L (resumeOwner P) := by
      have data := mem_suffixSource.mp em
      apply mem_ownedSource.mpr
      refine ⟨data.1,?_,?_,by simp [resumeOwner,data.2]⟩
      · exact ends.elim (fun h => h.1 ▸ um) (fun h => h.2 ▸ zm)
      · exact ends.elim (fun h => h.2 ▸ zm) (fun h => h.1 ▸ um)
    let named : OwnedSource G L (resumeOwner P) := ⟨e,build⟩
    have payment : g.transport named∈g.payment (resumeOwner P) :=
      List.mem_map.mpr ⟨named,List.mem_attach _ _,rfl⟩
    have apart := (List.nodup_append.mp (f.resume_replays_fresh E g keep sub nd)).2.2
    have actual : g.transport named∈(debitForest (Edge.graphComplete w) E).edges :=
      mem_debitForest.mpr ⟨Edge.mem_complete _,fun h => apart _ h _ payment rfl⟩
    refine ⟨g.transport named,actual,?_⟩
    have shape := g.transport_ends named
    change ((g.transport named).low=g.image e.low ∧ (g.transport named).high=g.image e.high) ∨
      ((g.transport named).high=g.image e.low ∧ (g.transport named).low=g.image e.high) at shape
    rcases ends with ⟨uL,zR⟩|⟨uR,zL⟩ <;> rcases shape with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨(congrArg g.image uL).trans a.symm,(congrArg g.image zR).trans b.symm⟩
    · exact .inr ⟨(congrArg g.image uL).trans a.symm,(congrArg g.image zR).trans b.symm⟩
    · exact .inr ⟨(congrArg g.image uR).trans b.symm,(congrArg g.image zL).trans a.symm⟩
    · exact .inl ⟨(congrArg g.image uR).trans b.symm,(congrArg g.image zL).trans a.symm⟩

theorem suffixOnNative_exact (E : List (Edge w)) (f : PartialEmbedding G (Edge.graphComplete w) P)
    (g : PartialEmbedding G (f.ownResidual E) L)
    (keep : ∀ u∈P,g.image u=f.image u) (sub : P⊆L) (nd : E.Nodup) :
    ((f.suffixOnNative E g keep sub nd).payment (fun _ => true)).Perm
      (g.payment (resumeOwner P)) := by
  let native := f.suffixOnNative E g keep sub nd
  have own (e : Edge v) :
      e∈ownedSource (suffixSource G P) L (fun _ => true) ↔ e∈ownedSource G L (resumeOwner P) := by
    rw [mem_ownedSource,mem_ownedSource,mem_suffixSource]
    simp [resumeOwner]
    grind
  apply (List.perm_ext_iff_of_nodup (native.payment_nodup _) (g.payment_nodup _)).mpr
  intro e
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    let a : OwnedSource G L (resumeOwner P) := ⟨u.val,(own _).mp u.property⟩
    exact List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩
  · intro h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    let a : OwnedSource (suffixSource G P) L (fun _ => true) := ⟨u.val,(own _).mpr u.property⟩
    exact List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.Regular.Layout
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem EarlyRun.append_native_resume {E : List (Edge (m+1+p))} {T : Tree}
    {P L : List (Fin T.order)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (f : PartialEmbedding T.graph Z.hostGraph P)
    (g : PartialEmbedding T.graph (f.ownResidual (Z.internalDebits++E)) L)
    (keep : ∀ u∈P,g.image u=f.image u) (sub : P⊆L)
    (inside : ∀ u∈L,g.image u∈Z.outerLabels) :
    ∃ after : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits after) ∧
      after.Perm (E++g.payment (PartialEmbedding.resumeOwner P)) := by
  let nd := run.disjoint Z Z.internal_debits_nodup
  let native := f.suffixOnNative _ g keep sub nd
  let after := E++native.payment (fun _ => true)
  exact ⟨after,⟨.add _ run _ _ native _ (.outer inside)⟩,
    (f.suffixOnNative_exact _ g keep sub nd).append_left E⟩

end BHPT.SmallCore.Regular.Layout
