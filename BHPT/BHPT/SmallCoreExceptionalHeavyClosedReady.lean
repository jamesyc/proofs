module
public import BHPT.SmallCoreExceptionalHeavyProgress

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat} {T : Tree} {E : List (Edge w)} {fixed : List (Fin T.order)}
variable {Q W wBan : List (Fin w)} {m a μ oc core cLoss dLoss fLoss : Nat}
variable (marker : Fin T.order→Bool) (root : Fin T.order)
variable (seed : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) fixed)
variable (i : Fin g) (rate : Fin T.order→Nat) (kind : Fin T.order→Fin 3)
  (C : Fin 3→List (Fin w)) (aux : Fin g→List (Fin w×Nat))
  (schedule suffix : List ScheduledWeight)

local notation "f" => (m*333/1000)
local notation "B" => (a+10031)

structure EnteredHeavyFacts (done pending : List (CoreMove T.order))
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed))
    (bk : HeavyPairBook g (Fin w)) (S : Fin w→Nat) where
  chron : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done pending P
  weights : WeightedHeavyPrefix bk m aux S
  source : HeavyEnteredRow i rate done P Q weights
  progress : ActualHeavyProgress C f schedule
    (((sampled pending).map (fun u=>(kind u,rate u)))++suffix) S
  active : mass (weights.paid i) Prod.snd+mass (sampled pending) rate≤10009*m
  other : ∀ j,j≠i→mass (weights.paid j) Prod.snd≤10009*m

theorem original_heavy_ready
    (big : 1000000≤m) (cut : heavyPairCutoff B≤m)
    (qND : Q.Nodup) (cellND : ∀ j,(C j).Nodup) (cellQ : ∀ j,C j⊆Q)
    (cellRoom : ∀ j,m/3≤(C j).length)
    (sep : ∀ j k,j≠k→∀ y∈C j,y∉C k)
    (apart : ∀ y∈W,y∉Q)
    (dsmall : 10000*cLoss≤m)
    (fixedApart : ∀ x,marker x=true→∀ u∈fixed,¬T.graph.Adj x u)
    (centerApart : ∀ x,marker x=true→∀ u,marker u=true→¬T.graph.Adj x u)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈fixed,(targetsInto E W (seed.image u)).length≤fLoss)
    (heavy : ∀ u,marker u=true→largeSite m (rate u)=true)
    (rowAux : ∀ j,mass (aux j) Prod.snd≤a*m)
    (colAux : ∀ x,Series (fun j=>forestLoad (aux j) x)≤a*m)
    (mean : μ≤10009*m) (jump : ∀ t∈schedule,t.2≤9*m)
    (funds : ∀ c,3*cellCharge c schedule≤m*μ+27*m)
    (done pending : List (CoreMove T.order))
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed))
    (R : CoreRun T (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed) P pending)
    (geom : R.addresses Q W [] wBan) (all : R.exactCenters Q [])
    (bk : HeavyPairBook g (Fin w)) (S : Fin w→Nat)
    (ok : Nonempty (EnteredHeavyFacts (oc:=oc) (core:=core) (Q:=Q) (W:=W) (m:=m)
      marker root seed i rate kind C aux schedule suffix done pending P bk S)) :
    HeavyReady i (fun u=>C (kind u)) rate f R bk S := by
  let valid := fun done pending P bk S => Nonempty (EnteredHeavyFacts (oc:=oc)
    (core:=core) (Q:=Q) (W:=W) (m:=m) marker root seed i rate kind C aux schedule suffix done pending P bk S)
  obtain ⟨t⟩ := ok
  apply ready_from_entered_history marker root seed i (fun u=>C (kind u)) rate
    big cut qND (fun u=>cellND (kind u)) (fun u=>cellQ (kind u)) (fun u=>cellRoom (kind u))
    dsmall fixedApart centerApart qRate dRate cRate fixedRate valid ?_ ?_ ?_
    done pending P t.chron R geom all bk S ⟨t⟩
  · intro done tail P x bk S t
    obtain ⟨t⟩ := t
    obtain ⟨r,lo,hi,rcut⟩ := heavy_pair_cutoff_pick cut
    have rowPaid (j : Fin g) : mass (t.weights.paid j) Prod.snd≤10031*m := by
      by_cases h : j=i
      · subst j
        have e := t.active
        omega
      · have e := t.other j h
        omega
    have colPaid (y : Fin w) : S y≤10031*m := by
      classical
      by_cases h : ∃ c,y∈C c
      · obtain ⟨c,h⟩ := h
        have up := t.progress.prefix_upper big mean cellND sep jump funds y c h
        omega
      · rw [reached_only_cell t.progress y (fun c bad=>h ⟨c,bad⟩)]
        exact Nat.zero_le _
    have rows (j : Fin g) : mass (t.weights.weights.row j) Prod.snd≤B*m := by
      rw [t.weights.rowEq,mass_append_exact,Nat.add_mul]
      exact (Nat.add_comm (10031*m) (a*m)) ▸ Nat.add_le_add (rowPaid j) (rowAux j)
    have cols (y : Fin w) : Series (fun j=>t.weights.weights.actual j y)≤B*m := by
      rw [←t.weights.weights.column_bill]
      exact t.weights.col_cap y a 10031 (colAux y) (colPaid y)
    exact ⟨t.weights.weights.actual,concrete_heavy_step_books t.chron t.weights i (cellQ (kind x))
      apart r lo hi rcut (by omega) rows cols (chosen_names t.source) t.source.exactAux⟩
  · intro done tail P x bk S a new free edge ht inside
    obtain ⟨t⟩ := ht
    exact ⟨⟨prefix_extend marker root seed a t.chron new free edge inside,
      t.weights,donor_preserves_row t.source x a new free edge,t.progress,t.active,t.other⟩⟩
  · intro done tail P x bk S y new free edge no pair ht hit least
    obtain ⟨t⟩ := ht
    have selected := (t.chron.markP (x,true) List.mem_cons_self).symm
    have h := mem_heavyMenu.mp hit
    have newPrefix := prefix_extend marker root seed y t.chron new free edge (cellQ _ h.2.1)
    let newWeight := t.weights.put i y (rate x) no pair (heavy x selected)
    have newRow := center_preserves_row t.source x y new free edge no pair (heavy x selected)
    let menu := heavyMenu bk i (C (kind x)) (centerChoices P x Q [])
    let e : Move w := ⟨y,rate x,menu⟩
    have budget : f≤menu.length := by
      obtain ⟨v,lo,hi,vc⟩ := heavy_pair_cutoff_pick cut
      have values (j : Fin g) : mass (t.weights.weights.row j) Prod.snd≤B*m := by
        rw [t.weights.rowEq,mass_append_exact,Nat.add_mul]
        have paid : mass (t.weights.paid j) Prod.snd≤10009*m := by
          by_cases h : j=i
          · subst j; have ex := t.active;omega
          · exact t.other j h
        have e := Nat.add_le_add paid (rowAux j)
        omega
      have loads (y : Fin w) : Series (fun j=>t.weights.weights.actual j y)≤B*m := by
        rw [←t.weights.weights.column_bill]
        apply t.weights.col_cap y a 10031 (colAux y)
        classical
        by_cases h : ∃ c,y∈C c
        · obtain ⟨c,h⟩ := h
          have up := t.progress.prefix_upper big mean cellND sep jump funds y c h
          omega
        · rw [reached_only_cell t.progress y (fun c bad=>h ⟨c,bad⟩)]
          exact Nat.zero_le _
      have book := concrete_heavy_step_books t.chron t.weights i (cellQ (kind x))
        apart v lo hi vc (by omega) values loads (chosen_names t.source) t.source.exactAux
      exact heavy_room_from_exact_rates
        (heavy_at_step marker root seed t.chron fixedApart centerApart qRate dRate cRate fixedRate)
        selected (cellQ (kind x)) (cellND (kind x)) qND bk i t.weights.weights.actual big cut
        (cellRoom (kind x)) book.heavy book.rows book.cols book.inCell dsmall
    have ndM : menu.Nodup := (forestChoices_nodup P x (maskForest_nodup qND)).filter _
    let oldProgress : ActualHeavyProgress C f schedule
      ((kind x,rate x)::((sampled tail).map (fun u=>(kind u,rate u)))++suffix) S := t.progress
    have newProgress := oldProgress.take e (t:=(kind x,rate x)) rfl h.2.1 hit
      (fun _ hm=>(mem_heavyMenu.mp hm).2.1) budget ndM least
    refine ⟨⟨newPrefix,newWeight,newRow,newProgress,?_,?_⟩⟩
    · change mass ((if i=i then (y,rate x)::t.weights.paid i else t.weights.paid i)) Prod.snd+mass (sampled tail) rate≤_
      rw [ite_eq_left rfl]
      have b := t.active
      change mass (t.weights.paid i) Prod.snd+(rate x+mass (sampled tail) rate)≤_ at b
      change rate x+mass (t.weights.paid i) Prod.snd+mass (sampled tail) rate≤_
      omega
    · intro j jn
      simpa only [newWeight,WeightedHeavyPrefix.put,ite_eq_right jn] using t.other j jn

end BHPT.SmallCore.ExceptionalSelected
