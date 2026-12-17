module
public import BHPT.SmallCoreAssistedRooted

@[expose] public section

namespace BHPT.SmallCore.Assisted.CoreRun

variable {T : Tree} {A : Graph w} {old : List (Fin T.order)}
  {P : PartialEmbedding T.graph A old} {steps : List (CoreMove T.order)}

/-- Full physical palette receipts for the center as well as the
deterministic donor vertices, including dated busy-list exclusions. -/
def addresses (Q W qBan wBan : List (Fin w)) :
    {old : List (Fin T.order)}→{P : PartialEmbedding T.graph A old}→
      {steps : List (CoreMove T.order)}→CoreRun T A old P steps→Prop
  | _, _, _, .finish => True
  | _, _, _, .donor _ a _ _ _ next => (a∈W ∧ a∉wBan) ∧ addresses Q W qBan wBan next
  | _, _, _, .center _ L _ _ _ _ next =>
    L⊆maskForest Q qBan ∧ ∀ a,addresses Q W qBan wBan (next a)

theorem place_addresses (R : CoreRun T A old P steps) (tr : List (Fin w)) (reached : R.law.Reached tr)
    (Q W qBan wBan : List (Fin w)) (proper : R.addresses Q W qBan wBan) :
    ∃ f : PartialEmbedding T.graph A (finalLive old steps),
      (∀ x∈old,f.image x=P.image x) ∧ (sampled steps).map f.image=tr ∧
      (∀ x∈sampled steps,f.image x∈Q ∧ f.image x∉qBan) ∧
      ∀ x∈donorSites steps,f.image x∈W ∧ f.image x∉wBan := by
  induction R generalizing tr with
  | @finish old f =>
    exact ⟨f,fun _ _ => rfl,by cases reached; rfl,by simp [sampled],by simp [donorSites]⟩
  | @donor old f rest x a new free edge next ih =>
    obtain ⟨G,holds,read,center,donor⟩ := ih tr reached proper.2
    let out := G.relist (nextLive:=finalLive old ((x,false)::rest))
      (by intro z; rw [step_live_mono])
    have atX : out.image x=a :=
      (holds x List.mem_cons_self).trans (f.grow_self new free edge)
    refine ⟨out,fun z zm => (holds z (List.mem_cons_of_mem _ zm)).trans
      (f.grow_old new free edge zm),read,center,?_⟩
    intro z zm
    rcases List.mem_cons.mp zm with eq|h
    · subst z; rw [atX]; exact proper.1
    · exact donor z h
  | @center old f rest x L new pos nd okay next ih =>
    change (ForestRun.draw L pos nd (fun a => (next a).law)).Reached tr at reached
    cases reached with
    | @step _ _ _ _ _ a sub entered =>
      obtain ⟨G,holds,read,center,donor⟩ := ih a sub entered (proper.2 a)
      let out := G.relist (nextLive:=finalLive old ((x,true)::rest))
        (by intro z; rw [step_live_mono])
      have atX : out.image x=a.val :=
        (holds x List.mem_cons_self).trans (f.grow_self new (okay a).1 (okay a).2)
      refine ⟨out,?_,?_,?_,donor⟩
      · intro z zm
        exact (holds z (List.mem_cons_of_mem _ zm)).trans (f.grow_old new (okay a).1 (okay a).2 zm)
      · change out.image x::(sampled rest).map out.image=a.val::sub
        rw [atX]
        exact congrArg (List.cons a.val) read
      · intro z zm
        rcases List.mem_cons.mp zm with h|h
        · subst z; rw [atX]; exact mem_maskForest.mp (proper.1 a.property)
        · exact center z h

end BHPT.SmallCore.Assisted.CoreRun
