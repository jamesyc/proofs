module
public import BHPT.SmallCoreExceptionalDonorOriginal

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

/-- Each unavailable original selected source is charged at its real
donor parent. The paid ledger bounds the grouped subtotal, not each
individual source independently. -/
theorem named_donor_obstruction {w : Nat} {τ : Type} (moves : List τ)
    (parent : τ→Fin w) (price : τ→Nat)
    (D : List (Edge w)) (dn : D.Nodup) (W : List (Fin w)) (x : Fin w)
    (B : DonorMeters w) {m p : Nat} (C : B.Caps m p)
    (accounted : ∀ y,mass (bucket moves parent y) price≤forestLoad B.selectedChildren y)
    (old : ∀ t∈moves,Orientation.name (x,parent t)∈D.map Subtype.val ∧ parent t∈W) :
    mass moves price≤(targetsInto D W x).length*(2000000*m) := by
  let N := targetsInto D W x
  have nd : N.Nodup := (debit_targets_nodup dn x).filter _
  have cover (t : τ) (tm : t∈moves) : parent t∈N :=
    old_target_into (old t tm).1 (old t tm).2
  have h := mass_weighted_bucket N nd moves parent price
  rw [List.filter_eq_self.mpr (fun t tm => decide_eq_true (cover t tm))] at h
  rw [←h]
  have a := DegreeLedger.sum_map_le N _ (fun _ => 2000000*m)
    (fun y _ => Nat.le_trans (accounted y) ((DonorMeters.donor_stop_bounds C).2.1 y))
  change _≤mass N (fun _ => 2000000*m) at a
  rwa [mass_const,Nat.mul_comm (2000000*m) N.length] at a

/-- A literal missing physical edge to a different eligible donor is
an entry in the cumulative paid ledger. -/
theorem no_contact_is_paid {w : Nat} {D : List (Edge w)} {x y : Fin w}
    (ne : x≠y) (missing : ¬(debitForest (Edge.graphComplete w) D).Adj x y) :
    Orientation.name (x,y)∈D.map Subtype.val := by
  by_cases em : Edge.ofDistinct x y ne∈D
  · exact List.mem_map.mpr ⟨_,em,by rw [Leaf.name_ofDistinct]⟩
  · have av : Edge.ofDistinct x y ne∈(debitForest (Edge.graphComplete w) D).edges :=
      mem_debitForest.mpr ⟨Edge.mem_complete _,em⟩
    apply False.elim
    apply missing
    refine ⟨_,av,?_⟩
    unfold Edge.ofDistinct
    split <;> simp [Edge.low,Edge.high]


/-- There are exactly the three permitted reasons to lose a fixed
label in its assigned cell. A blocked adjacency is an already paid
edge to the actual unique earlier donor parent. -/
theorem native_heavy_omission {w g : Nat} {T : Tree} {D : List (Edge w)}
    {Q W C baseBan : List (Fin w)} {oc core gc cLoss dLoss fLoss : Nat}
    {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) (done.map Prod.fst++fixed)}
    {tag : Fin T.order→Bool} {s r : Fin T.order}
    (A : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag s r)
    (B : HeavyPairBook g (Fin w)) (i : Fin g) (selected : tag s=true)
    (covers : ∀ u∈done.map Prod.fst++fixed,P.image u∈Q→P.image u∈B.atGuest i)
    (apart : ∀ y∈W,y∉Q) (sub : C⊆Q) (x : Fin w) (xc : x∈C) (admit : x∉baseBan)
    (lost : x∉heavyMenu B i C (centerChoices P s Q baseBan)) :
    x∈B.atGuest i ∨ x∈B.pairBan i ∨
      ∃ u∈donorSites done,T.graph.Adj s u ∧ P.image u∈targetsInto D W x := by
  classical
  by_cases atx : x∈B.atGuest i
  · exact .inl atx
  by_cases pair : x∈B.pairBan i
  · exact .inr (.inl pair)
  have clean : x∉(done.map Prod.fst++fixed).map P.image := by
    intro h
    obtain ⟨u,um,eq⟩ := List.mem_map.mp h
    exact atx (eq ▸ covers u um (eq.symm ▸ sub xc))
  have dx : ¬∀ u∈done.map Prod.fst++fixed,T.graph.Adj s u→
      (debitForest (Edge.graphComplete w) D).Adj x (P.image u) := by
    intro avail
    exact lost (mem_heavyMenu.mpr ⟨mem_forestChoices.mpr
      ⟨mem_maskForest.mpr ⟨sub xc,admit⟩,clean,avail⟩,xc,pair⟩)
  simp only [Classical.not_forall] at dx
  obtain ⟨u,um,edge,blocked⟩ := dx
  have uDone := (List.mem_append.mp um).resolve_right
    (fun v => A.fixedApart selected u v edge)
  have donor : u∈donorSites done := ((roster_split done u).mp uDone).resolve_left
    (fun h => A.centerApart selected u (A.markerTrue u h) edge)
  have ne : x≠P.image u := fun eq=>apart _ (A.donor u donor) (eq ▸ sub xc)
  have pay := no_contact_is_paid ne blocked
  exact .inr (.inr ⟨u,donor,edge,old_target_into pay (A.donor u donor)⟩)

end BHPT.SmallCore.ExceptionalSelected
