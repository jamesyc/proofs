module
public import BHPT.SmallCoreExceptionalHeavyDebitCredit

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat} {T : Tree} {Host : Graph w}

/-- A proof-only replay of the exact native menus and pair charges.
There is no second draw and no algorithmic cache or state in this proof. -/
inductive HeavyTrace (i : Fin g) (cell : Fin T.order→List (Fin w))
    (rate : Fin T.order→Nat) :
    {known : List (Fin T.order)}→{P : PartialEmbedding T.graph Host known}→
    {todo : List (CoreMove T.order)}→(run : CoreRun T Host known P todo)→
    HeavyPairBook g (Fin w)→List (Move w)→HeavyPairBook g (Fin w)→Prop
  | done {known P book} :
      HeavyTrace i cell rate (.finish : CoreRun T Host known P []) book [] book
  | donor {known P todo x a u fresh ac rest book bill out}
      (tail : HeavyTrace i cell rate rest book bill out) :
      HeavyTrace i cell rate (@CoreRun.donor _ _ _ known P todo x a u fresh ac rest) book bill out
  | center {known P todo x L new pos nd legal next book bill out}
      (a : {y // y∈heavyMenu book i (cell x) L})
      (used : book.atGuest i⊆known.map P.image)
      (tail : HeavyTrace i cell rate (next ⟨a.val,(mem_heavyMenu.mp a.property).1⟩)
        (book.put i a.val (fun r=>(legal ⟨a.val,(mem_heavyMenu.mp a.property).1⟩).1 (used r))
          (mem_heavyMenu.mp a.property).2.2) bill out) :
      HeavyTrace i cell rate (@CoreRun.center _ _ _ known P todo x L new pos nd legal next) book
        (⟨a.val,rate x,heavyMenu book i (cell x) L⟩::bill) out

theorem realize_heavy_run_traced {old : List (Fin T.order)} {P : PartialEmbedding T.graph Host old}
    {steps : List (CoreMove T.order)} (R : CoreRun T Host old P steps)
    (i : Fin g) (cell : Fin T.order→List (Fin w)) (rate : Fin T.order→Nat)
    (floor : Nat) (pos : 0<floor) (B : HeavyPairBook g (Fin w)) (S : Fin w→Nat)
    (ready : HeavyReady i cell rate floor R B S) :
    ∃ L : List (Move w), ∃ B' : HeavyPairBook g (Fin w),
      HeavyTrace i cell rate R B L B' ∧
      R.law.Reached (L.map Move.host) ∧ Legal S L ∧
      L.map Move.weight=(sampled steps).map rate ∧
      HeavyCellMatch cell floor L (sampled steps) ∧
      B'.atGuest i=(L.map Move.host).reverse++B.atGuest i ∧
      B'.selected i=(L.map Move.host).reverse++B.selected i ∧
      ∀ j,j≠i→B'.atGuest j=B.atGuest j ∧ B'.selected j=B.selected j := by
  induction R generalizing B S with
  | finish =>
    exact ⟨[],B,.done,.finish,.done _,rfl,.nil,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | donor x a new free edge next ih =>
    obtain ⟨L,B',tr,reach,law,weight,scope,atI,selected,other⟩ := ih B S ready
    exact ⟨L,B',.donor tr,reach,law,weight,scope,atI,selected,other⟩
  | center x L new lp nd legal next ih =>
    obtain ⟨size,charge,follow⟩ := ready
    let M := heavyMenu B i (cell x) L
    obtain ⟨a,am,min⟩ := finite_minimum M (Nat.lt_of_lt_of_le pos size) S
    let h := mem_heavyMenu.mp am
    let a₀ : {a // a∈L} := ⟨a,h.1⟩
    let C := B.put i a (fun r => (legal a₀).1 (charge r)) h.2.2
    let e : Move w := ⟨a,rate x,M⟩
    obtain ⟨K,B',tr,reach,law,weight,scope,atI,selected,other⟩ :=
      ih a₀ C (update S e) (follow ⟨a,am⟩ min)
    refine ⟨e::K,B',.center ⟨a,am⟩ charge tr,.step (a:=a₀) reach,.step S e K am min law,
      congrArg (List.cons (rate x)) weight,.cons ⟨?_,size,nd.filter _⟩ scope,?_,?_,?_⟩
    · intro y hm
      exact (mem_heavyMenu.mp hm).2.1
    · simp [atI,C,HeavyPairBook.put,e,List.append_assoc]
    · simp [selected,C,HeavyPairBook.put,e,List.append_assoc]
    · intro j jm
      obtain ⟨one,two⟩ := other j jm
      simpa [C,HeavyPairBook.put,jm] using And.intro one two

namespace HeavyTrace

theorem monotone {old : List (Fin T.order)} {P : PartialEmbedding T.graph Host old}
    {todo : List (CoreMove T.order)} {R : CoreRun T Host old P todo}
    {i : Fin g} {cell : Fin T.order→List (Fin w)} {rate : Fin T.order→Nat}
    {B F : HeavyPairBook g (Fin w)} {L : List (Move w)}
    (tr : HeavyTrace i cell rate R B L F) :
    ∀ j,B.atGuest j⊆F.atGuest j := by
  induction tr with
  | done => exact fun _ _ a=>a
  | donor _ ih => exact ih
  | @center old P todo x L new pos nd ok next B bill F a used tr ih =>
    intro j u um
    apply ih j
    by_cases eq : j=i
    · subst j; simpa only [HeavyPairBook.put,ite_eq_left rfl,ite_true] using (List.mem_cons_of_mem a.val um)
    · simpa only [HeavyPairBook.put,ite_eq_right eq] using um

/-- At a fixed final address, each missed move is already charged to the
same row by injection/pair exclusion, or to the actual earlier original
donor joined by a missing named physical edge. -/
structure OmissionStep {D : List (Edge w)} (i : Fin g)
    (cell : Fin T.order→List (Fin w)) (W : List (Fin w)) (root : Fin T.order)
    (rate : Fin T.order→Nat) (F : HeavyPairBook g (Fin w))
    (finalImage : Fin T.order→Fin w) (s : Fin T.order) (e : Move w) : Prop where
  vertexWeight : e.weight=rate s
  inCell : e.host∈cell s
  missed : ∀ x∈cell s,x∉e.allowed →
    i∈pairBlockedGuests F x ∨
      ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth root u<T.graph.depth root s ∧
        finalImage u∈targetsInto D W x

variable {D : List (Edge w)}
local notation "Native" => (debitForest (Edge.graphComplete w) D)

theorem at_head_omission {known : List (Fin T.order)}
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) known)
    (Q W : List (Fin w)) (root : Fin T.order) (B F : HeavyPairBook g (Fin w))
    (i : Fin g) (s : Fin T.order) (cell : List (Fin w)) (x : Fin w) (xm : x∈cell)
    (palette : cell⊆Q) (off : ∀ y∈W,y∉Q)
    (core : known⊆T.coreLabels)
    (covered : ∀ u∈known,P.image u∈Q→P.image u∈B.atGuest i)
    (rooted : ∀ u∈known,T.graph.Adj s u→P.image u∈W ∧ T.graph.depth root u<T.graph.depth root s)
    (future : Fin T.order→Fin w) (preserved : ∀ u∈known,future u=P.image u)
    (mono : ∀ j,B.atGuest j⊆F.atGuest j)
    (bad : x∉heavyMenu B i cell (centerChoices P s Q [])) :
    i∈pairBlockedGuests F x ∨
      ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth root u<T.graph.depth root s ∧
        future u∈targetsInto D W x := by
  classical
  refine (Classical.em (i∈pairBlockedGuests B x)).elim (fun h=>.inl (guest_book_mono B F mono _ h)) (fun pair=>.inr ?_)
  have clean : x∉known.map P.image := by
    intro h
    obtain ⟨u,um,eq⟩ := List.mem_map.mp h
    exact pair (injection_off B (eq ▸ covered u um (eq.symm ▸ palette xm)))
  have safe : x∉B.pairBan i := fun h=>pair (pair_rejected_owner B h)
  have failed : ¬∀ u∈known,T.graph.Adj s u→(Native).Adj x (P.image u) :=
    fun h=>bad (mem_heavyMenu.mpr ⟨mem_forestChoices.mpr
      ⟨mem_maskForest.mpr ⟨palette xm,List.not_mem_nil⟩,clean,h⟩,xm,safe⟩)
  simp only [Classical.not_forall] at failed
  obtain ⟨u,um,adj,fail⟩ := failed
  obtain ⟨wm,depth⟩ := rooted u um adj
  have diff : x≠P.image u := fun eq=>off _ wm (eq ▸ palette xm)
  exact ⟨u,core um,T.graph.adj_symm adj,depth,preserved u um ▸ old_target_into (no_contact_is_paid diff fail) wm⟩

inductive Omissions (E : List (Edge w)) (i : Fin g) (cell : Fin T.order→List (Fin w))
    (W : List (Fin w)) (root : Fin T.order) (rate : Fin T.order→Nat)
    (F : HeavyPairBook g (Fin w)) (finalImage : Fin T.order→Fin w) :
    List (Fin T.order)→List (Move w)→Prop
  | nil : Omissions E i cell W root rate F finalImage [] []
  | cons {s ss e es} :
      OmissionStep (D:=E) i cell W root rate F finalImage s e →
      Omissions E i cell W root rate F finalImage ss es →
      Omissions E i cell W root rate F finalImage (s::ss) (e::es)

def Prior {known : List (Fin T.order)} (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) known)
    (Q W : List (Fin w)) (root : Fin T.order) (B : HeavyPairBook g (Fin w))
    (i : Fin g) (todo : List (CoreMove T.order)) : Prop :=
  (∀ u∈known,P.image u∈Q→P.image u∈B.atGuest i) ∧
  (∀ s∈sampled todo,∀ u∈known,T.graph.Adj s u→P.image u∈W ∧ T.graph.depth root u<T.graph.depth root s)

set_option maxHeartbeats 1600000 in
theorem replay_omissions {known : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) known}
    {todo : List (CoreMove T.order)}
    {R : CoreRun T (debitForest (Edge.graphComplete w) D) known P todo}
    {i : Fin g} {cell : Fin T.order→List (Fin w)} {rate : Fin T.order→Nat}
    {B F : HeavyPairBook g (Fin w)} {bill : List (Move w)}
    (tr : HeavyTrace i cell rate R B bill F) (Q W wBan : List (Fin w)) (root : Fin T.order)
    (palette : ∀ s,cell s⊆Q) (off : ∀ y∈W,y∉Q)
    (addresses : R.addresses Q W [] wBan) (menus : R.exactCenters Q [])
    (prior : Prior P Q W root B i todo)
    (core : finalLive known todo⊆T.coreLabels)
    (ascending : todo.Pairwise (fun u v => T.graph.depth root u.1≤T.graph.depth root v.1))
    (independent : ∀ u∈sampled todo,∀ v∈sampled todo,¬T.graph.Adj u v) :
    ∃ out : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) (finalLive known todo),
      (∀ u∈known,out.image u=P.image u) ∧
      (sampled todo).map out.image=bill.map Move.host ∧
      (∀ u∈sampled todo,out.image u∈Q) ∧
      (∀ u∈donorSites todo,out.image u∈W ∧ out.image u∉wBan) ∧
      Omissions D i cell W root rate F out.image (sampled todo) bill := by
  induction tr with
  | done =>
    exact ⟨_,fun _ _=>rfl,rfl,by simp [sampled],by simp [donorSites],.nil⟩
  | @donor known P todo x a new fresh ac next B bill F tr ih =>
    have head : a∈W ∧ a∉wBan := addresses.1
    have lower (s : Fin T.order) (sm : s∈sampled todo) (adj : T.graph.Adj s x) :
        T.graph.depth root x<T.graph.depth root s := by
      have m := (roster_split todo s).mpr (.inl sm)
      obtain ⟨t,tm,named⟩ := List.mem_map.mp m
      have le := (List.pairwise_cons.mp ascending).1 t tm
      change T.graph.depth root x≤T.graph.depth root t.1 at le
      rw [named] at le
      exact (adjacent_depth_direction T root (T.graph.adj_symm adj)).resolve_right (by omega)
    have pre : Prior (P.grow x a new fresh ac) Q W root B i todo := by
      constructor
      · intro u um uq
        rcases List.mem_cons.mp um with e|h
        · subst u; rw [P.grow_self new fresh ac] at uq
          exact False.elim (off _ head.1 uq)
        · rw [P.grow_old new fresh ac h] at uq ⊢
          exact prior.1 u h uq
      · intro s sm u um edge
        rcases List.mem_cons.mp um with e|h
        · subst u; rw [P.grow_self new fresh ac]
          exact ⟨head.1,lower s sm edge⟩
        · rw [P.grow_old new fresh ac h]
          exact prior.2 s sm u h edge
    obtain ⟨f,keep,read,centers,donors,od⟩ :=
      ih addresses.2 menus pre (by rw [CoreRun.step_live_mono known x todo false]; exact core)
        (List.pairwise_cons.mp ascending).2 independent
    let out := f.relist (nextLive:=finalLive known ((x,false)::todo))
      (by intro z; rw [CoreRun.step_live_mono])
    have hx : out.image x=a := (keep x List.mem_cons_self).trans (P.grow_self _ _ _)
    refine ⟨out,?_,read,centers,?_,od⟩
    · intro u um; exact (keep u (List.mem_cons_of_mem _ um)).trans (P.grow_old _ _ _ um)
    · intro u um
      rcases List.mem_cons.mp um with e|h
      · subst u; rwa [hx]
      · exact donors u h
  | @center known P todo s choices new pos nd legal next B bill F a used tr ih =>
    let a₀ : {x // x∈choices} := ⟨a.val,(mem_heavyMenu.mp a.property).1⟩
    let B' := B.put i a.val (fun r=>(legal a₀).1 (used r)) (mem_heavyMenu.mp a.property).2.2
    have aq : a.val∈Q := palette s (mem_heavyMenu.mp a.property).2.1
    have pre : Prior (P.grow s a₀.val new (legal a₀).1 (legal a₀).2) Q W root B' i todo := by
      constructor
      · intro u um uq
        rcases List.mem_cons.mp um with e|h
        · subst u; rw [P.grow_self new (legal a₀).1 (legal a₀).2]
          simp [B',HeavyPairBook.put,a₀]
        · rw [P.grow_old new (legal a₀).1 (legal a₀).2 h]
          have found := prior.1 u h (by simpa only [P.grow_old new (legal a₀).1 (legal a₀).2 h] using uq)
          simpa [B',HeavyPairBook.put] using Or.inr found
      · intro t tm u um edge
        rcases List.mem_cons.mp um with e|h
        · subst u; exact False.elim (independent t (List.mem_cons_of_mem _ tm) s List.mem_cons_self edge)
        · rw [P.grow_old new (legal a₀).1 (legal a₀).2 h]
          exact prior.2 t (List.mem_cons_of_mem _ tm) u h edge
    obtain ⟨f,keep,read,centers,donors,od⟩ :=
      ih (addresses.2 a₀) (menus.2 a₀) pre (by rw [CoreRun.step_live_mono known s todo true]; exact core)
        (List.pairwise_cons.mp ascending).2
        (fun u um v vm => independent u (List.mem_cons_of_mem _ um) v (List.mem_cons_of_mem _ vm))
    let out := f.relist (nextLive:=finalLive known ((s,true)::todo)) (by intro z; rw [CoreRun.step_live_mono])
    have hx : out.image s=a.val := (keep _ List.mem_cons_self).trans (P.grow_self _ _ _)
    have preserve : ∀ u∈known,out.image u=P.image u :=
      fun u um=>(keep u (List.mem_cons_of_mem _ um)).trans (P.grow_old _ _ _ um)
    refine ⟨out,preserve,?_,?_,donors,.cons ⟨rfl,(mem_heavyMenu.mp a.property).2.1,?_⟩ od⟩
    · change out.image s::(sampled todo).map out.image=a.val::bill.map Move.host
      rw [hx]; exact congrArg (List.cons a.val) read
    · intro u um
      rcases List.mem_cons.mp um with e|h
      · subst u; rwa [hx]
      · exact centers u h
    · intro x xm missed
      have block : x∉heavyMenu B i (cell s) (centerChoices P s Q []) := by
        rw [←menus.1]; exact missed
      exact at_head_omission P Q W root B F i s (cell s) x xm (palette s) off (fun _ h=>core (List.mem_append_right _ h)) prior.1
        (prior.2 s List.mem_cons_self) out.image preserve
        (monotone (R:=.center s choices new pos nd legal next) (.center a used tr)) block

end HeavyTrace
end BHPT.SmallCore.ExceptionalSelected
