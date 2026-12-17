module
public import BHPT.SmallCoreUniform

@[expose] public section

/-! Real adaptive forest placement: each positive-probability trace
is exactly the newly assigned original low labels in their original
root-depth order, and every branch keeps the same denominator bound. -/
namespace BHPT.SmallCore

/-- Construct an actual uniform forest run without an oracle for legal
histories. Fixed edges, private anchor and blacklist are present throughout
the recursive placement; later conditional laws may depend on earlier images. -/
theorem runActualForest_inPalette (T : Tree) (H : Graph w) (root : Fin T.order)
    (R : List (Fin w)) (usableParent : Fin w → Prop) (fixed done pending : List (Fin T.order))
    (initial : PartialEmbedding T.graph H (done++fixed))
    (floor : Nat) (positive : 0<floor)
    (distinct : R.Nodup) (parentPool : ∀ a∈R, usableParent a)
    (layout : ((done++pending)++fixed).Nodup)
    (ordered : (done++pending).Pairwise (fun x y => T.graph.depth root x≤T.graph.depth root y))
    (length : floor+(done++pending).length≤R.length)
    (doneUsable : ∀ y∈done, usableParent (initial.image y))
    (partner : ∀ a, usableParent a → floor+(done++pending).length≤(forestNeighbors H R a).length)
    (notFixed : ∀ a∈R, ∀ y∈fixed, a≠initial.image y)
    (attached : ∀ x∈pending, ∀ y∈fixed, T.graph.Adj x y → ∀ a∈R, H.Adj a (initial.image y)) :
    ∃ run : ForestRun w pending.length, run.enough floor ∧
      ∀ tr, run.Reached tr →
        ∃ f : PartialEmbedding T.graph H ((done++pending)++fixed),
          (∀ z∈done++fixed, f.image z=initial.image z) ∧ pending.map f.image=tr ∧
            (∀ z∈pending, f.image z∈R) := by
  classical
  induction pending generalizing done with
  | nil =>
    refine ⟨.finished,trivial,?_⟩
    intro tr reached
    cases reached
    exact ⟨initial.relist (by simp),fun _ _ => rfl,rfl,by simp⟩
  | cons x xs ih =>
    have earlier (y : Fin T.order) (hy : y∈done) :
        T.graph.depth root y≤T.graph.depth root x :=
      (List.pairwise_append.mp ordered).2.2 _ hy _ List.mem_cons_self
    have hx : x∉done++fixed := by
      have left := List.nodup_append.mp layout
      intro inLive
      rcases List.mem_append.mp inLive with hd | hf
      · exact (List.nodup_append.mp left.1).2.2 x hd x List.mem_cons_self rfl
      · exact left.2.2 x (List.mem_append_right done List.mem_cons_self) x hf rfl
    let A := forestChoices initial x R
    have historySize : done.length≤(done++x::xs).length := by simp
    have large : floor≤A.length :=
      forestChoices_lower T H root initial x R usableParent floor distinct
        (Nat.le_trans (Nat.add_le_add_left historySize floor) length) earlier doneUsable
        (fun a h => Nat.le_trans (Nat.add_le_add_left historySize floor) (partner a h))
        notFixed (attached x List.mem_cons_self)
    let nextMap (a : {a : Fin w // a∈A}) : PartialEmbedding T.graph H ((done++[x])++fixed) :=
      let chosen := mem_forestChoices.mp a.property
      (initial.grow x a.val hx chosen.2.1 chosen.2.2).relist (by
        intro y
        simp [List.mem_append,or_assoc,or_comm])
    have carry (a : {a : Fin w // a∈A}) (y : Fin T.order) (hy : y∈done++fixed) :
        (nextMap a).image y=initial.image y :=
      initial.grow_old hx (mem_forestChoices.mp a.property).2.1
        (mem_forestChoices.mp a.property).2.2 hy
    have atX (a : {a : Fin w // a∈A}) : (nextMap a).image x=a.val :=
      initial.grow_self hx (mem_forestChoices.mp a.property).2.1
        (mem_forestChoices.mp a.property).2.2
    have split : (done++[x])++xs=done++x::xs := by simp [List.append_assoc]
    have follow (a : {a : Fin w // a∈A}) :
        ∃ s : ForestRun w xs.length, s.enough floor ∧
          ∀ tr, s.Reached tr →
            ∃ f : PartialEmbedding T.graph H (((done++[x])++xs)++fixed),
              (∀ y∈(done++[x])++fixed, f.image y=(nextMap a).image y) ∧
                xs.map f.image=tr ∧ (∀ y∈xs,f.image y∈R) := by
      refine ih (done++[x]) (nextMap a) (by rwa [split]) (by rwa [split])
        (by rwa [split]) ?_ (by rwa [split]) ?_ ?_
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · rw [carry _ _ (List.mem_append_left _ hy)]
          exact doneUsable y hy
        · have eq : y=x := List.mem_singleton.mp hy
          rw [eq,atX]
          exact parentPool a.val (mem_forestChoices.mp a.property).1
      · intro b hb y hy
        rw [carry _ _ (List.mem_append_right _ hy)]
        exact notFixed b hb y hy
      · intro z hz y hy e b hb
        rw [carry _ _ (List.mem_append_right _ hy)]
        exact attached z (List.mem_cons_of_mem _ hz) y hy e b hb
    let next (a : {a : Fin w // a∈A}) := Classical.choose (follow a)
    refine ⟨.draw A (Nat.lt_of_lt_of_le positive large)
      (forestChoices_nodup initial x distinct) next,⟨large,fun a => (Classical.choose_spec (follow a)).1⟩,?_⟩
    intro tr reached
    cases reached with
    | @step _ _ _ _ _ a tail entered =>
      obtain ⟨f,old,pay,new⟩ := (Classical.choose_spec (follow a)).2 tail entered
      let result := f.relist (nextLive := (done++x::xs)++fixed) (by rw [split]; simp)
      refine ⟨result,?_,?_,?_⟩
      · intro y hy
        have ext : y∈(done++[x])++fixed := by
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ (List.mem_append_left _ hy)
          · exact List.mem_append_right _ hy
        exact (old y ext).trans (carry a y hy)
      · change f.image x::xs.map f.image=a.val::tail
        have hx' : x∈(done++[x])++fixed :=
          List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        rw [old x hx',atX,pay]

      · intro y hy
        rcases List.mem_cons.mp hy with hyx | hs
        · subst y
          have hx' : x∈(done++[x])++fixed :=
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
          change f.image x∈R
          rw [old x hx',atX]
          exact (mem_forestChoices.mp a.property).1
        · exact new y hs

/-- The original API is a projection of the stronger physical receipt. -/
theorem runActualForest (T : Tree) (H : Graph w) (root : Fin T.order)
    (R : List (Fin w)) (usableParent : Fin w → Prop) (fixed done pending : List (Fin T.order))
    (initial : PartialEmbedding T.graph H (done++fixed))
    (floor : Nat) (positive : 0<floor)
    (distinct : R.Nodup) (parentPool : ∀ a∈R, usableParent a)
    (layout : ((done++pending)++fixed).Nodup)
    (ordered : (done++pending).Pairwise (fun x y => T.graph.depth root x≤T.graph.depth root y))
    (length : floor+(done++pending).length≤R.length)
    (doneUsable : ∀ y∈done, usableParent (initial.image y))
    (partner : ∀ a, usableParent a → floor+(done++pending).length≤(forestNeighbors H R a).length)
    (notFixed : ∀ a∈R, ∀ y∈fixed, a≠initial.image y)
    (attached : ∀ x∈pending, ∀ y∈fixed, T.graph.Adj x y → ∀ a∈R, H.Adj a (initial.image y)) :
    ∃ run : ForestRun w pending.length, run.enough floor ∧
      ∀ tr, run.Reached tr →
        ∃ f : PartialEmbedding T.graph H ((done++pending)++fixed),
          (∀ z∈done++fixed, f.image z=initial.image z) ∧ pending.map f.image=tr := by
  obtain ⟨run,enough,each⟩ := runActualForest_inPalette T H root R usableParent
    fixed done pending initial floor positive distinct parentPool layout ordered length
    doneUsable partner notFixed attached
  refine ⟨run,enough,fun tr ht => ?_⟩
  obtain ⟨f,old,images,_⟩ := each tr ht
  exact ⟨f,old,images⟩

end BHPT.SmallCore
