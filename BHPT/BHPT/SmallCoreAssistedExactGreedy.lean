module
public import BHPT.SmallCoreExceptionalSpreadResume
public import BHPT.SmallCoreGreedyRealize

@[expose] public section

namespace BHPT.SmallCore.Assisted.CoreRun
open RegularGreedy

def indexChoices (label : Fin d→Fin w) (L : List (Fin w)) : List (Fin d) :=
  (List.finRange d).filter (fun x => decide (label x∈L))

theorem mem_indexChoices {label : Fin d→Fin w} {L : List (Fin w)} {x : Fin d} :
    x∈indexChoices label L ↔ label x∈L := by simp [indexChoices]

theorem indexChoices_len (label : Fin d→Fin w)
    (inj : ∀ x y,label x=label y→x=y) (L : List (Fin w)) (nd : L.Nodup)
    (sub : L⊆(List.finRange d).map label) : (indexChoices label L).length=L.length := by
  let S := indexChoices label L
  have sn : S.Nodup := (List.nodup_finRange d).filter _
  have mn : (S.map label).Nodup := List.pairwise_map.mpr (sn.imp (fun ne e => ne (inj _ _ e)))
  have perm : (S.map label).Perm L := (List.perm_ext_iff_of_nodup mn nd).mpr (by
    intro a
    constructor
    · intro hm
      obtain ⟨x,xm,e⟩ := List.mem_map.mp hm
      exact e ▸ mem_indexChoices.mp xm
    · intro hm
      obtain ⟨x,_,e⟩ := List.mem_map.mp (sub hm)
      exact List.mem_map.mpr ⟨x,mem_indexChoices.mpr (e.symm ▸ hm),e⟩)
  simpa using perm.length_eq

/-- The greedy trace remembers the literal physical palette of each
sample choice. In donor moves, no weight is charged. Thus omissions
can subsequently be classified using the actual donor parent and
the original occupied names visited on this exact path. -/
inductive ExactGreedy {T : Tree} {A : Graph w} (label : Fin d→Fin w)
    (weight : Fin T.order→Nat) (Q qBan : List (Fin w)) :
    {live : List (Fin T.order)} → {f : PartialEmbedding T.graph A live} →
    {moves : List (CoreMove T.order)} →
    CoreRun T A live f moves → (Fin d→Nat) → List (Move d) → Prop
  | finish {live f} (S : Fin d→Nat) : ExactGreedy label weight Q qBan (.finish (old:=live) (f:=f)) S []
  | donor {live pending} {f : PartialEmbedding T.graph A live} (x a new free edge) {R : CoreRun T A (x::live) (f.grow x a new free edge) pending}
      {S L} : ExactGreedy label weight Q qBan R S L →
      ExactGreedy label weight Q qBan (.donor x a new free edge R) S L
  | center {live pending} {f : PartialEmbedding T.graph A live} (x choices new pos nd legal)
      {R : (a : {a // a∈choices})→CoreRun T A (x::live) (f.grow x a.val new (legal a).1 (legal a).2) pending}
      (exactList : choices=centerChoices f x Q qBan)
      (S : Fin d→Nat) (a : Fin d) (am : label a∈choices) (L : List (Move d))
      (min : ∀ b∈indexChoices label choices,S a≤S b)
      (later : ExactGreedy label weight Q qBan (R ⟨label a,am⟩)
        (update S ⟨a,weight x,indexChoices label choices⟩) L) :
      ExactGreedy label weight Q qBan (.center x choices new pos nd legal R) S
        (⟨a,weight x,indexChoices label choices⟩::L)

theorem ExactGreedy.readout {T : Tree} {A : Graph w} {label : Fin d→Fin w}
    {weight : Fin T.order→Nat} {Q qBan : List (Fin w)}
    {live moves} {f : PartialEmbedding T.graph A live} {R : CoreRun T A live f moves} {S L}
    (G : ExactGreedy label weight Q qBan R S L) :
    R.law.Reached (L.map fun m => label m.host) ∧ Legal S L ∧ L.map Move.weight=(sampled moves).map weight := by
  induction G with
  | finish => exact ⟨.finish,.done _,rfl⟩
  | donor _ _ _ _ _ _ ih => exact ih
  | center x _ _ _ _ _ _ _ a am _ min _ ih =>
    exact ⟨.step (a:=⟨label a,am⟩) ih.1,
      .step _ _ _ (mem_indexChoices.mpr am) min ih.2.1,
      congrArg (List.cons (weight x)) ih.2.2⟩

theorem choose_exact_greedy {T : Tree} {A : Graph w}
    {live moves} {f : PartialEmbedding T.graph A live}
    (R : CoreRun T A live f moves) (label : Fin d→Fin w)
    (inj : ∀ x y,label x=label y→x=y) (weight : Fin T.order→Nat)
    (Q qBan : List (Fin w)) (eQ : Q=(List.finRange d).map label)
    (floor : Nat) (stock : R.localStock Q floor) (exactC : R.exactCenters Q qBan)
    (S : Fin d→Nat) :
    ∃ L,ExactGreedy label weight Q qBan R S L ∧
      ∀ m : Move d,m∈L→floor≤m.allowed.length ∧ m.allowed.Nodup := by
  induction R generalizing S with
  | finish => exact ⟨[],.finish _,by simp⟩
  | donor x a new free edge _ ih =>
    obtain ⟨L,h,c⟩ := ih stock exactC S
    exact ⟨L,.donor x a new free edge h,c⟩
  | center x M new pos nd legal R ih =>
    have sub : M⊆(List.finRange d).map label := eQ ▸ stock.2.1
    have len := indexChoices_len label inj M nd sub
    have n : 0<(indexChoices label M).length := len ▸ pos
    obtain ⟨a,am,lo⟩ := finite_minimum _ n S
    let left : Move d := ⟨a,weight x,indexChoices label M⟩
    let t : {a // a∈M} := ⟨label a,mem_indexChoices.mp am⟩
    obtain ⟨L,G,cap⟩ := ih t (stock.2.2 t) (exactC.2 t) (update S left)
    refine ⟨left::L,.center x M new pos nd legal exactC.1 S a t.property L lo G,?_⟩
    intro m mm
    rcases List.mem_cons.mp mm with e|rest
    · subst m
      exact ⟨len ▸ stock.1,(List.nodup_finRange d).filter _⟩
    · exact cap _ rest

end BHPT.SmallCore.Assisted.CoreRun
