module
public import BHPT.SmallCoreExceptionalHeavyReadyRate

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat} {T : Tree} {E : List (Edge w)} {fixed : List (Fin T.order)}
variable {Q W wBan : List (Fin w)} {m B oc core cLoss dLoss fLoss : Nat}
variable (marker : Fin T.order→Bool) (root : Fin T.order)
variable (seed : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) fixed)
local notation "H" => (debitForest (Edge.graphComplete w) E)

structure HeavyStepBooks (i : Fin g) (orig : Fin g→Fin w→Nat)
    (done : List (CoreMove T.order)) (P : PartialEmbedding T.graph H (done.map Prod.fst++fixed))
    (b : HeavyPairBook g (Fin w)) (cell : List (Fin w)) (m B : Nat) : Prop where
  attach : b.atGuest i⊆(done.map Prod.fst++fixed).map P.image
  heavy : ∀ j x,x∈b.atGuest j→largeSite m (orig j x)=true
  rows : ∀ j,mass (b.atGuest j) (orig j)≤B*m
  cols : ∀ x,mass (guestAt b x) (fun j=>orig j x)≤B*m
  inCell : 10000*(centerOccupied P cell).length≤m

theorem heavy_at_step {done tail : List (CoreMove T.order)} {x : Fin T.order} {tag : Bool}
    {P : PartialEmbedding T.graph H (done.map Prod.fst++fixed)}
    (S : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done ((x,tag)::tail) P)
    (fixedApart : ∀ x,marker x=true→∀ u∈fixed,¬T.graph.Adj x u)
    (centerApart : ∀ x,marker x=true→∀ u,marker u=true→¬T.graph.Adj x u)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈fixed,(targetsInto E W (seed.image u)).length≤fLoss) :
    AtStep (oc:=oc) (core:=core) (gc:=fixed.length) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P marker x root where
  doneND := (List.nodup_append.mp (List.nodup_append.mp S.nd).1).1
  before := fun y ym=>S.prior y ym x List.mem_cons_self
  markerTrue := by
    intro u um
    obtain ⟨a,am,eq⟩ := List.mem_map.mp um
    have z := List.mem_filter.mp am
    exact eq ▸ (S.markD a z.1).symm.trans z.2
  center := S.cImage
  donor := S.dImage
  cCount := Nat.le_trans (Nat.le_add_right _ _) S.withinQ
  dCount := Nat.le_trans (Nat.le_add_right _ _) S.withinCore
  fCount := rfl
  toQ := qRate
  toW₀ := dRate
  toW₁ := cRate
  guardW := fun u hu => (S.keepFixed u hu).symm ▸ fixedRate u hu
  fixedApart := fixedApart x
  centerApart := centerApart x

/-- Numerical evidence at an actual terminal-eligible prefix, plus
closure under literal donor and minimum-load center moves. This
retains the exact map of all old original names, including old donors. -/
theorem ready_from_entered_history (i : Fin g)
    (cell : Fin T.order→List (Fin w)) (rate : Fin T.order→Nat)
    (big : 1000000≤m) (orderCut : heavyPairCutoff B≤m)
    (qND : Q.Nodup) (cellND : ∀ u,(cell u).Nodup) (cellQ : ∀ u,cell u⊆Q)
    (cellRoom : ∀ u,m/3≤(cell u).length)
    (dsmall : 10000*cLoss≤m)
    (fixedApart : ∀ x,marker x=true→∀ u∈fixed,¬T.graph.Adj x u)
    (centerApart : ∀ x,marker x=true→∀ u,marker u=true→¬T.graph.Adj x u)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈fixed,(targetsInto E W (seed.image u)).length≤fLoss)
    (Valid : ∀ (done _pending : List (CoreMove T.order)),
      PartialEmbedding T.graph H (done.map Prod.fst++fixed)→HeavyPairBook g (Fin w)→(Fin w→Nat)→Prop)
    (atCenter : ∀ done tail P x b S,Valid done ((x,true)::tail) P b S→
      ∃ orig,HeavyStepBooks i orig done P b (cell x) m B)
    (afterDonor : ∀ done tail P x b S a new free edge,
      Valid done ((x,false)::tail) P b S→a∈W→
        Valid ((x,false)::done) tail (P.grow x a new free edge) b S)
    (afterCenter : ∀ done tail P x b S a new free edge (q : a∉b.atGuest i) (pair : a∉b.pairBan i),
      Valid done ((x,true)::tail) P b S→
      a∈heavyMenu b i (cell x) (centerChoices P x Q [])→
      (∀ y∈heavyMenu b i (cell x) (centerChoices P x Q []),S a≤S y)→
        Valid ((x,true)::done) tail (P.grow x a new free edge) (b.put i a q pair)
          (update S ⟨a,rate x,heavyMenu b i (cell x) (centerChoices P x Q [])⟩))
    (done pending : List (CoreMove T.order))
    (P : PartialEmbedding T.graph H (done.map Prod.fst++fixed))
    (s : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done pending P)
    (R : CoreRun T H (done.map Prod.fst++fixed) P pending)
    (geom : R.addresses Q W [] wBan) (all : R.exactCenters Q [])
    (b : HeavyPairBook g (Fin w)) (S : Fin w→Nat) (ok : Valid done pending P b S) :
    HeavyReady i cell rate (m*333/1000) R b S := by
  induction pending generalizing done b S with
  | nil => cases R; trivial
  | cons h tail ih =>
    rcases h with ⟨x,tag⟩
    cases R with
    | donor x a fresh free edge next =>
      exact ih ((x,false)::done) _ (prefix_extend marker root seed a s fresh free edge geom.1.1)
        next geom.2 all b S (afterDonor done tail P x b S a fresh free edge ok geom.1.1)
    | center x L fresh lp nd legal next =>
      obtain ⟨orig,data⟩ := atCenter done tail P x b S ok
      have exactRoom := heavy_room_from_exact_rates
        (heavy_at_step marker root seed s fixedApart centerApart qRate dRate cRate fixedRate)
        ((s.markP (x,true) List.mem_cons_self).symm)
        (cellQ x) (cellND x) qND b i orig big orderCut (cellRoom x)
        data.heavy data.rows data.cols data.inCell dsmall
      have eL := all.1
      rw [←eL] at exactRoom
      refine ⟨exactRoom,data.attach,?_⟩
      intro a minimum
      let h := mem_heavyMenu.mp a.property
      let a₀ : {a // a∈L} := ⟨a.val,h.1⟩
      have move := afterCenter done tail P x b S a.val fresh (legal a₀).1 (legal a₀).2
        (fun t => (legal a₀).1 (data.attach t)) h.2.2 ok
      rw [←eL] at move
      have room := ih ((x,true)::done) _
        (prefix_extend marker root seed a.val s fresh (legal a₀).1 (legal a₀).2 (cellQ x h.2.1))
        (next a₀) (geom.2 a₀) (all.2 a₀) _ _ (move a.property minimum)
      exact room

end BHPT.SmallCore.ExceptionalSelected
