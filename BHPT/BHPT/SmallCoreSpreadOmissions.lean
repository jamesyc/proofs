module
public import BHPT.SmallCoreSpreadExpansion
public import BHPT.SmallCoreExceptionalSpreadNativeContinuation
public import BHPT.SmallCoreExceptionalSpreadGreedy

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.SpreadMarch
open Assisted DiffuseOwner ExceptionalSpread SiteInventory RegularGreedy
open Assisted.CoreRun
variable {T : Tree} {A : Graph w} {label : Fin d→Fin w}
  {Q W wBan : List (Fin w)} {live : List (Fin T.order)}
  {steps : List (CoreMove T.order)} {f : PartialEmbedding T.graph A live}
  {R : CoreRun T A live f steps} {S : Fin d→Nat} {L : List (Move d)}

def LossTest (T : Tree) (root : Fin T.order) (A : Graph w) (live : List (Fin T.order))
    (image : Fin T.order→Fin w) (name : Fin w) (charge : Fin T.order→Nat) :=
  ∀ x∈live, (name∈live.map image ∨ ∃ y∈live,T.graph.Adj x y ∧
    T.graph.depth root y≤T.graph.depth root x ∧ ¬A.Adj name (image y)) → tipCount T x≤charge x

private theorem omitted_cons (x : Fin d) (e : Move d) (L : List (Move d)) :
    omitted (e::L) (allowedAt x)=(if x∈e.allowed then 0 else e.weight)+omitted L (allowedAt x) := by
  unfold omitted weight mass
  by_cases hit : x∈e.allowed <;> simp [allowedAt,hit]

theorem exact_loss (G : ExactGreedy label (tipCount T) Q [] R S L)
    (book : R.addresses Q W [] wBan) (root : Fin T.order)
    (order : (steps.map Prod.fst).Pairwise (fun u v => T.graph.depth root u≤T.graph.depth root v))
    (past : ∀ u∈live,∀ v∈steps.map Prod.fst,T.graph.depth root u≤T.graph.depth root v) :
    ∃ g : PartialEmbedding T.graph A (finalLive live steps),
      (∀ u∈live,g.image u=f.image u) ∧
      (sampled steps).map g.image=L.map (fun m => label m.host) ∧
      (∀ u∈sampled steps,g.image u∈Q) ∧
      (∀ u∈donorSites steps,g.image u∈W ∧ g.image u∉wBan) ∧
      ∀ j,label j∈Q→∀ cost,LossTest T root A (finalLive live steps) g.image (label j) cost →
        omitted L (allowedAt j)≤mass (sampled steps) cost := by
  induction G with
  | @finish old f s =>
    exact ⟨f,fun _ _ => rfl,rfl,by simp [sampled],by simp [donorSites],fun _ _ _ _ => Nat.zero_le _⟩
  | @donor old rest f x a new free edge next s tape _ ih =>
    have ord := List.pairwise_cons.mp order
    obtain ⟨g,keep,trace,center,donor,loss⟩ := ih book.2 ord.2 (by
      intro u um v vm
      rcases List.mem_cons.mp um with rfl|h
      · exact ord.1 v vm
      exact past u h v (List.mem_cons_of_mem _ vm))
    let out := g.relist (nextLive:=finalLive old ((x,false)::rest)) (by intro z;rw [step_live_mono])
    have atX : out.image x=a := (keep x List.mem_cons_self).trans (f.grow_self new free edge)
    refine ⟨out,fun z zm => (keep z (List.mem_cons_of_mem _ zm)).trans
      (f.grow_old new free edge zm),trace,center,?_,?_⟩
    · intro z zm
      rcases List.mem_cons.mp zm with rfl|h
      · rw [atX];exact book.1
      exact donor z h
    · intro j jm c test
      apply loss j jm c
      exact Eq.mpr (congrArg (fun l => LossTest T root A l g.image (label j) c) (step_live_mono _ _ _ false)) test
  | @center old rest f x choices new pos nd legal next exactList s a am tape _ _ ih =>
    have ord := List.pairwise_cons.mp order
    let v : {v // v∈choices} := ⟨label a,am⟩
    obtain ⟨g,keep,trace,center,donor,loss⟩ := ih (book.2 v) ord.2 (by
      intro u um z zm
      rcases List.mem_cons.mp um with rfl|h
      · exact ord.1 z zm
      exact past u h z (List.mem_cons_of_mem _ zm))
    let out := g.relist (nextLive:=finalLive old ((x,true)::rest)) (by intro z;rw [step_live_mono])
    have atX : out.image x=label a := (keep x List.mem_cons_self).trans
      (f.grow_self new (legal v).1 (legal v).2)
    have oldEq (z) (zm : z∈old) : out.image z=f.image z :=
      (keep z (List.mem_cons_of_mem _ zm)).trans (f.grow_old new (legal v).1 (legal v).2 zm)
    refine ⟨out,oldEq,(congrArg (fun y => y::(sampled rest).map g.image) atX).trans (congrArg (List.cons (label a)) trace),?_,donor,?_⟩
    · intro u um
      rcases List.mem_cons.mp um with rfl|h
      · rw [atX]; exact (mem_maskForest.mp (book.1 am)).1
      exact center u h
    intro j jm c test
    rw [omitted_cons]
    apply Nat.add_le_add _ (loss j jm c (Eq.mpr (congrArg (fun l => LossTest T root A l g.image (label j) c) (step_live_mono _ _ _ true)) test))
    change (if j∈indexChoices label choices then 0 else tipCount T x)≤c x
    split
    · exact Nat.zero_le _
    rename_i bad
    have sub : x::old⊆finalLive old ((x,true)::rest) := by
      rw [←step_live_mono]
      exact List.subset_append_right _ _
    apply test x (sub List.mem_cons_self)
    apply Classical.byContradiction
    intro no
    apply bad
    rw [mem_indexChoices,exactList]
    refine mem_forestChoices.mpr ⟨mem_maskForest.mpr ⟨jm,by simp⟩,?_,?_⟩
    · intro h
      obtain ⟨u,um,eq⟩ := List.mem_map.mp h
      exact no (.inl (List.mem_map.mpr ⟨u,sub (List.mem_cons_of_mem _ um),(oldEq _ um).trans eq⟩))
    · intro u um edge
      rw [←oldEq u um]
      exact Classical.byContradiction fun na => no (.inr ⟨u,sub (List.mem_cons_of_mem _ um),edge,
        past u um x List.mem_cons_self,na⟩)

theorem one_mass (l : List α) (w : α→Nat) (x) (xm : x∈l) : w x≤mass l w := by
  induction l with
  | nil => simp at xm
  | cons y l ih =>
    change w x≤w y+mass l w
    rcases List.mem_cons.mp xm with rfl|a
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih a) (Nat.le_add_left _ _)

theorem omission_invoice (g : PartialEmbedding T.graph A live) (root : Fin T.order)
    (aux later : List (Fin T.order)) (nd : later.Nodup) (into : later⊆aux)
    (core : later⊆T.coreLabels) (name : Fin w) (blocked : List (Fin w))
    (invoice : ∀ cost,LossTest T root A live g.image name cost →
        omitted L (allowedAt j)≤mass later cost)
    (blockedParent : ∀ x∈later,∀ y∈live,T.graph.Adj x y → ¬A.Adj name (g.image y) →
      g.image y∈W ∧ g.image y∈blocked) :
    omitted L (allowedAt j)≤(if name∈live.map g.image then mass later (tipCount T) else 0)
      + mass blocked (forestLoad (prepay g W (childFee T root aux))) := by
  by_cases taken : name∈live.map g.image
  · rw [ite_eq_left taken]
    exact Nat.le_trans (invoice _ (fun _ _ _ => Nat.le_refl _)) (Nat.le_add_right _ _)
  rw [ite_eq_right taken,Nat.zero_add]
  let parents := live.filter (fun y => decide (g.image y∈W))
  let active := parents.filter (fun y => decide (g.image y∈blocked))
  let dueAt := fun x y => if x∈due T root aux y then tipCount T x else 0
  let fee := fun x => mass active (dueAt x)
  let cost := fun x => if x∈later then fee x else tipCount T x
  have test : LossTest T root A live g.image name cost := by
    intro x _ h
    unfold cost
    split
    · rename_i hx
      obtain ⟨y,ym,adj,old,dead⟩ := h.resolve_left taken
      have older := (adjacent_depth_direction T root (T.graph.adj_symm adj)).resolve_right (by omega)
      have owes : x∈due T root aux y := List.mem_filter.mpr
        ⟨(children_iff T root [] y x).mpr ⟨⟨core hx,by simp⟩,T.graph.adj_symm adj,older⟩,decide_eq_true (into hx)⟩
      obtain ⟨yw,yb⟩ := blockedParent x hx y ym adj dead
      have ym' : y∈active := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ym,decide_eq_true yw⟩,decide_eq_true yb⟩
      exact Nat.le_trans (Nat.le_of_eq (ite_eq_left owes).symm) (one_mass active (dueAt x) y ym')
    exact Nat.le_refl _
  apply Nat.le_trans (invoice _ test)
  have costEq : mass later cost=mass later fee :=
    congrArg List.sum (List.map_congr_left (fun u h => ite_eq_left h))
  rw [costEq]
  unfold fee
  rw [mass_exchange later active dueAt]
  apply Nat.le_trans (m:=mass active (childFee T root aux))
  · apply DegreeLedger.sum_map_le
    intro y _
    have duend : (due T root aux y).Nodup := (children_nd T root [] y).filter _
    have sub : later.filter (fun x => decide (x∈due T root aux y))⊆due T root aux y :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have price := mass_sub (nd.filter _) duend sub (tipCount T)
    unfold mass at price
    rw [DegreeLedger.sum_filter_as_weight] at price
    simpa only [decide_eq_true_eq,dueAt,mass,childFee] using price
  have eq (x : Fin w) :
      forestLoad (prepay g W (childFee T root aux)) x =
        mass parents (fun y => if g.image y=x then childFee T root aux y else 0) := by
    simp only [forestLoad,prepay,mass,List.map_map,Function.comp_def,parents]
  rw [show forestLoad (prepay g W (childFee T root aux)) =
      (fun x => mass parents (fun y => if g.image y=x then childFee T root aux y else 0)) from funext eq]
  rw [mass_exchange blocked parents (fun x y => if g.image y=x then childFee T root aux y else 0)]
  unfold active mass
  rw [DegreeLedger.sum_filter_as_weight]
  apply DegreeLedger.sum_map_le
  intro y _
  split
  · rename_i hit
    have h := one_mass blocked (fun x => if g.image y=x then childFee T root aux y else 0)
      (g.image y) (of_decide_eq_true hit)
    simpa only [ite_true,mass] using h
  exact Nat.zero_le _

end BHPT.SmallCore.Regular.Layout.SpreadMarch
