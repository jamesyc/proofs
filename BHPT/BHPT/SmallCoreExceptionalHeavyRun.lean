module
public import BHPT.SmallCoreExceptionalHeavyCellMass
public import BHPT.SmallCoreExceptionalSelectedHeavyStep

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat} {T : Tree} {A : Graph w}

/-- The whole legal menu, filtered by the assigned cell and the current
pair book. It is not a choice of a favorable sublist. -/
def heavyMenu (B : HeavyPairBook g (Fin w)) (i : Fin g) (cell choices : List (Fin w)) :=
  choices.filter (fun x => decide (x∈cell ∧ x∉B.pairBan i))

theorem mem_heavyMenu {B : HeavyPairBook g (Fin w)} {i : Fin g} {cell choices : List (Fin w)} {x : Fin w} :
    x∈heavyMenu B i cell choices ↔ x∈choices ∧ x∈cell ∧ x∉B.pairBan i := by
  simp [heavyMenu]

/-- The chronological no-stop test. At every real selected step it
requires the required number of choices in the current book; only
least-loaded legal branches need be certified to continue. A donor
does not alter selected occupancy or loads. -/
def HeavyReady (i : Fin g) (cell : Fin T.order→List (Fin w))
    (rate : Fin T.order→Nat) (floor : Nat) :
    {old : List (Fin T.order)}→{P : PartialEmbedding T.graph A old}→
    {steps : List (CoreMove T.order)}→CoreRun T A old P steps→
    HeavyPairBook g (Fin w)→(Fin w→Nat)→Prop
  | _,_,_,.finish,_,_ => True
  | _,_,_,.donor _ _ _ _ _ next,B,S => HeavyReady i cell rate floor next B S
  | old,P,_,.center x L _ _ _ legal next,B,S =>
    floor≤(heavyMenu B i (cell x) L).length ∧ ∃ charge : B.atGuest i⊆old.map P.image,
    ∀ a : {a // a∈heavyMenu B i (cell x) L},
      (∀ y∈heavyMenu B i (cell x) L,S a.val≤S y)→
      let h := mem_heavyMenu.mp a.property
      let a₀ : {a // a∈L} := ⟨a.val,h.1⟩
      let B' := B.put i a.val (fun r => (legal a₀).1 (charge r)) h.2.2
      HeavyReady i cell rate floor (next a₀) B'
        (update S ⟨a.val,rate x,heavyMenu B i (cell x) L⟩)

inductive HeavyCellMatch (cell : Fin T.order→List (Fin w)) (floor : Nat) :
    List (Move w)→List (Fin T.order)→Prop
  | nil : HeavyCellMatch cell floor [] []
  | cons {e x L xs} : (e.allowed⊆cell x ∧ floor≤e.allowed.length ∧ e.allowed.Nodup)→
    HeavyCellMatch cell floor L xs→HeavyCellMatch cell floor (e::L) (x::xs)

/-- Resolve an already checked chronological no-stop test into one
actual placement, exact least-load trace, and updated occupancy book. -/
theorem realize_heavy_run {old : List (Fin T.order)} {P : PartialEmbedding T.graph A old}
    {steps : List (CoreMove T.order)} (R : CoreRun T A old P steps)
    (i : Fin g) (cell : Fin T.order→List (Fin w)) (rate : Fin T.order→Nat)
    (floor : Nat) (pos : 0<floor) (B : HeavyPairBook g (Fin w)) (S : Fin w→Nat)
    (ready : HeavyReady i cell rate floor R B S) :
    ∃ L : List (Move w), ∃ B' : HeavyPairBook g (Fin w),
      R.law.Reached (L.map Move.host) ∧ Legal S L ∧
      L.map Move.weight=(sampled steps).map rate ∧
      HeavyCellMatch cell floor L (sampled steps) ∧
      B'.atGuest i=(L.map Move.host).reverse++B.atGuest i ∧
      B'.selected i=(L.map Move.host).reverse++B.selected i ∧
      ∀ j,j≠i→B'.atGuest j=B.atGuest j ∧ B'.selected j=B.selected j := by
  induction R generalizing B S with
  | finish =>
    exact ⟨[],B,.finish,.done _,rfl,.nil,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | donor x a new free edge next ih =>
    exact ih B S ready
  | center x L new lp nd legal next ih =>
    obtain ⟨size,charge,follow⟩ := ready
    let M := heavyMenu B i (cell x) L
    obtain ⟨a,am,min⟩ := finite_minimum M (Nat.lt_of_lt_of_le pos size) S
    let h := mem_heavyMenu.mp am
    let a₀ : {a // a∈L} := ⟨a,h.1⟩
    let C := B.put i a (fun r => (legal a₀).1 (charge r)) h.2.2
    let e : Move w := ⟨a,rate x,M⟩
    obtain ⟨K,B',reach,law,weight,scope,atI,selected,other⟩ :=
      ih a₀ C (update S e) (follow ⟨a,am⟩ min)
    refine ⟨e::K,B',.step (a:=a₀) reach,.step S e K am min law,
      congrArg (List.cons (rate x)) weight,.cons ⟨?_,size,nd.filter _⟩ scope,?_,?_,?_⟩
    · intro y hm
      exact (mem_heavyMenu.mp hm).2.1
    · simp [atI,C,HeavyPairBook.put,e,List.append_assoc]
    · simp [selected,C,HeavyPairBook.put,e,List.append_assoc]
    · intro j jm
      obtain ⟨one,two⟩ := other j jm
      simpa [C,HeavyPairBook.put,jm] using And.intro one two


/-- Comparing the restricted stock with the cell-local physical
neighborhood calculation uses membership, not list order. -/
theorem heavy_menu_length_matches {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph A old) (x : Fin T.order)
    (Q cell ban : List (Fin w)) (b : HeavyPairBook g (Fin w)) (i : Fin g)
    (ndQ : Q.Nodup) (ndC : cell.Nodup) (sub : cell⊆Q) :
    (heavyMenu b i cell (centerChoices P x Q ban)).length=
      (centerChoices P x cell (b.pairBan i++ban)).length := by
  have pn := (forestChoices_nodup P x (maskForest_nodup (banned:=ban) ndQ)).filter
    (fun x => decide (x∈cell ∧ x∉b.pairBan i))
  have qn := forestChoices_nodup P x (maskForest_nodup (banned:=b.pairBan i++ban) ndC)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup pn qn).mpr
  intro y
  simp only [List.mem_filter,decide_eq_true_eq]
  simp only [mem_forestChoices,mem_maskForest,List.mem_append,not_or]
  constructor
  · rintro ⟨⟨⟨_,hb⟩,hf,ha⟩,hc,hp⟩
    exact ⟨⟨hc,hp,hb⟩,hf,ha⟩
  · rintro ⟨⟨hc,hp,hb⟩,hf,ha⟩
    exact ⟨⟨⟨sub hc,hb⟩,hf,ha⟩,hc,hp⟩

theorem real_heavy_room {E : List (Edge w)}
    {Q W cell ban : List (Fin w)} {oc core gc cLoss dLoss fLoss floor : Nat}
    {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
    {tag : Fin T.order→Bool} {x r : Fin T.order}
    (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag x r)
    (selected : tag x=true) (apart : ∀ y∈W,y∉Q)
    (sub : cell⊆Q) (nd : cell.Nodup) (ndQ : Q.Nodup)
    (B : HeavyPairBook g (Fin w)) (i : Fin g) (row col : Nat)
    (rCap : ∀ j,(B.atGuest j).length≤row)
    (cCap : ∀ y,(guestAt B y).length≤col)
    (room : floor+col*(row*row)+ban.length+oc+gc+cLoss≤cell.length) :
    floor≤(heavyMenu B i cell (centerChoices P x Q ban)).length := by
  rw [heavy_menu_length_matches P x Q cell ban B i ndQ nd sub]
  apply center_room_in_cell S selected apart sub nd
  rw [List.length_append]
  have bp := B.pair_ban_count row col rCap cCap i
  omega

end BHPT.SmallCore.ExceptionalSelected
