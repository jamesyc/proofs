module
public import BHPT.SmallCoreAssistedClosedTipRun
public import BHPT.SmallCoreClosedFrameBook

@[expose] public section

namespace BHPT.SmallCore.Assisted
open MultiLeaf DiffuseOwner BlockEligibility

private theorem frame_wait_parent {T : Tree} {H : Graph w} (A : Frame T H)
    (u : Fin T.order) (um : u∈A.pending) (cover : T.coreLabels⊆A.live) :
    A.waitAt (A.placed.image (A.parent u))≤tipCount T (A.parent u) := by
  let x := A.placed.image (A.parent u)
  let L := A.pending.filter (fun t => decide (A.placed.image (A.parent t)=x))
  have sub : L⊆withheldLeaves T.graph (A.parent u) := by
    intro z zm
    obtain ⟨zm,h⟩ := List.mem_filter.mp zm
    have same := A.placed.injectiveOn (A.parentLive z zm) (A.parentLive u um) (of_decide_eq_true h)
    have off : z∉T.coreLabels := fun hc => A.separate z (cover hc) zm
    rw [Tree.mem_coreLabels] at off
    have degree := T.graph.degree_pos_of_adj (A.parentEdge z zm)
    exact tip_membership.mpr ⟨by omega,by rw [←same]; exact T.graph.adj_symm (A.parentEdge z zm)⟩
  have nd : L.Nodup := A.pendingND.filter _
  exact nd.length_le_of_subset sub

private theorem frame_wait_charge {T : Tree} {H : Graph w} (A : Frame T H)
    (x : Fin w) (big : 2≤T.size) (cover : T.coreLabels⊆A.live)
    (val : Nat) (enough : ∀ u∈T.coreLabels,A.placed.image u=x→tipCount T u≤val) :
    A.waitAt x≤val := by
  let L := A.pending.filter (fun t => decide (A.placed.image (A.parent t)=x))
  by_cases no : L=[]
  · change L.length≤_
    simp [no]
  obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil L no
  have unpack := List.mem_filter.mp um
  have atX : A.placed.image (A.parent u)=x := of_decide_eq_true unpack.2
  have bound := frame_wait_parent A u unpack.1 cover
  rw [atX] at bound
  exact Nat.le_trans bound (enough _ (A.pending_parent_core big cover unpack.1) atX)

namespace ClosedTransfers
variable {F : Fin w→Tree} {Q W : List (Fin w)} {q n b K d : Nat}
  {M : IterationParameters Q W q n b d}
  {L : List (ClosedGuest F q K n b)} {r : Nat}
  {first : IterationStock M L r} {last : IterationStock M ([] : List (ClosedGuest F q K n b)) d}

theorem waits (S : ClosedTransfers M first last) (large : ∀ g∈L,2≤(F g.id).size) :
    (∀ y∈W,mass S.dates (fun f => f.2.waitAt y)≤forestLoad (S.newTipCharge M) y) ∧
    (∀ y∈Q,mass S.dates (fun f => f.2.waitAt y)≤forestLoad S.newSiteCharge y) := by
  induction S with
  | finish => simp [dates,newTipCharge,newSiteCharge,forestLoad,mass]
  | @more g rest r old step next status last later ih =>
    have small := large g List.mem_cons_self
    obtain ⟨nextW,nextQ⟩ := ih (fun g h => large g (List.mem_cons_of_mem _ h))
    have covers (u) (um : u∈(F g.id).coreLabels) :
        u∈finalLive g.source.fixed g.source.steps++step.extra :=
      List.mem_append_left _ ((g.source.core_live u).mpr um)
    let A := Frame.from_anchor step.extended g.source.g₀
      (List.mem_append_left _ (g.source.center_bundle_live List.mem_cons_self)) covers
    have cv : (F g.id).coreLabels⊆A.live := fun _ h => covers _ h
    have stable (u) (h : u∈(F g.id).coreLabels) :
        A.placed.image u=step.embedding.image u := step.keeps _ ((g.source.core_live _).mpr h)
    constructor
    · intro y yw
      have one := A.waitAt_le_tipCharge step.embedding W small cv stable yw
      have more := nextW y yw
      change A.waitAt y+mass later.dates (fun f => f.2.waitAt y)≤
        forestLoad (later.newTipCharge M++tipCharge step.embedding W) y
      unfold forestLoad
      rw [mass_append_exact]
      exact Nat.le_trans (Nat.add_le_add one more) (Nat.le_of_eq (Nat.add_comm _ _))
    · intro y yq
      have one : A.waitAt y≤forestLoad (g.source.weightBill step.embedding) y := by
        apply frame_wait_charge A y small cv
        intro u uc atY
        have v : step.embedding.image u=y := (stable u uc).symm.trans atY
        have here := (g.source.core_live _).mpr uc
        have src : u∈g.source.g₀::g.source.g₁::g.source.centers := by
          rcases g.source.center_or_donor u here with e|e|e|e
          · exact List.mem_cons.mpr (.inl e)
          · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
          · exact False.elim (M.separated _ (step.donorLocations _ e) (v.symm ▸ yq))
        rw [g.source.weight_bill_at step.embedding y u src v]
        exact Nat.le_refl _
      have more := nextQ y yq
      change A.waitAt y+mass later.dates (fun f => f.2.waitAt y)≤
        forestLoad (later.newSiteCharge++g.source.weightBill step.embedding) y
      unfold forestLoad
      rw [mass_append_exact]
      exact Nat.le_trans (Nat.add_le_add one more) (Nat.le_of_eq (Nat.add_comm _ _))

end ClosedTransfers
end BHPT.SmallCore.Assisted
