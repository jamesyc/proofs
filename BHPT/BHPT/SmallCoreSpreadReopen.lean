module
public import BHPT.SmallCoreSpreadOmissions
public import BHPT.SmallCoreExceptionalSpreadNativeContinuation
public import BHPT.SmallCoreExceptionalSpreadGreedy

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.SpreadMarch
open Assisted DiffuseOwner ExceptionalSpread SiteInventory RegularGreedy
open Assisted.CoreRun

variable {w n b : Nat} {Q W : List (Fin w)} {T : Tree} {A : Graph w}
  {live : List (Fin T.order)} (f : PartialEmbedding T.graph A live)

theorem clipped_price (W : List (Fin w)) (d : Nat) (x : Fin w)
    (wx : x∈W) {u} (um : u∈live) (eq : f.image u=x) :
    clipped T d u≤forestLoad (prepay f W (clipped T d)) x := by
  have hit : (x,clipped T d u)∈prepay f W (clipped T d) :=
    List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨um,decide_eq_true (eq.symm ▸ wx)⟩,by simp [eq]⟩
  exact (by simpa only [ite_true,forestLoad] using
    one_mass _ (fun r => if r.1=x then r.2 else 0) _ hit)

structure Billed (Q W : List (Fin w)) (n b : Nat) (E : List (Edge w))
    (clip book : List (Fin w×Nat)) : Prop where
  wq : ∀ x∈W,(targetsInto E Q x).length≤forestLoad clip x
  ww : ∀ x∈W,qStop Q.length*(targetsInto E W x).length≤(qStop Q.length+b)*forestLoad clip x
  qw : ∀ x∈Q,n*(targetsInto E W x).length≤100*b*forestLoad book x

theorem bill_frame (owner : Edge T.order→Bool) (L : List (Fin T.order))
    (sub : live⊆T.coreLabels)
    (count : L.length≤qStop Q.length) (size : T.coreGraph.edges.length≤b)
    (center : ∀ u∈live,f.image u∈Q→u∈L)
    (ratio : ∀ u∈L,n*T.coreGraph.degree u≤100*b*tipCount T u) :
    Billed Q W n b (f.payment owner) (prepay f W (clipped T Q.length))
      (L.map fun u => (f.image u,tipCount T u)) := by
  have localBound (x : Fin w) (Y : List (Fin w)) {u} (um : u∈live) (eq : f.image u=x) :
      (targetsInto (f.payment owner) Y x).length≤T.coreGraph.degree u :=
    Nat.le_trans (List.length_filter_le ..)
      (Nat.le_trans (f.payment_debit_charge owner um eq) ((charge_subset f sub).2 u))
  constructor
  · intro x xw
    let R := targetsInto (f.payment owner) Q x
    by_cases z : R=[]
    · change R.length≤_;rw [z];exact Nat.zero_le _
    obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil R z
    obtain ⟨⟨u,um,_,_,eq,_⟩,_⟩ := actual_debit_contact f owner ym
    apply Nat.le_trans _ (clipped_price f W Q.length x xw um eq)
    refine Nat.le_min.mpr ⟨localBound x Q um eq,?_⟩
    have nd : R.Nodup := (debit_targets_nodup (f.payment_nodup owner) x).filter _
    have inc : R⊆L.map f.image := by
      intro a am
      obtain ⟨⟨_,_,v,vm,_,ve,_⟩,aq⟩ := actual_debit_contact f owner am
      exact List.mem_map.mpr ⟨v,center v vm (ve.symm ▸ aq),ve⟩
    exact Nat.le_trans (nd.length_le_of_subset inc) (by rw [List.length_map];exact count)
  · intro x xw
    by_cases z : targetsInto (f.payment owner) W x=[]
    · rw [z,List.length_nil,Nat.mul_zero];exact Nat.zero_le _
    obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil _ z
    obtain ⟨⟨u,um,_,_,eq,_⟩,_⟩ := actual_debit_contact f owner ym
    have a : T.coreGraph.degree u≤b := Nat.le_trans (List.length_filter_le ..) size
    exact Nat.le_trans (Nat.mul_le_mul_left _ (localBound x W um eq))
      (Nat.le_trans (clipped_rescale a) (Nat.mul_le_mul_left _ (clipped_price f W Q.length x xw um eq)))
  · intro x xq
    by_cases z : targetsInto (f.payment owner) W x=[]
    · rw [z,List.length_nil,Nat.mul_zero];exact Nat.zero_le _
    obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil _ z
    obtain ⟨⟨u,um,_,_,eq,_⟩,_⟩ := actual_debit_contact f owner ym
    have ul := center u um (eq.symm ▸ xq)
    let I := L.map fun u => (f.image u,tipCount T u)
    have hit : (x,tipCount T u)∈I := List.mem_map.mpr ⟨u,ul,by simp [eq]⟩
    have cost : tipCount T u≤forestLoad I x := by
      simpa only [ite_true,forestLoad] using one_mass I (fun r => if r.1=x then r.2 else 0) _ hit
    exact Nat.le_trans (Nat.mul_le_mul_left _ (localBound x W um eq))
      (Nat.le_trans (ratio u ul) (Nat.mul_le_mul_left _ cost))

theorem target_sub {M N : List (Edge w)} (sub : M.Sublist N) (W : List (Fin w)) (x) :
    (targetsInto M W x).Sublist (targetsInto N W x) :=
  List.Sublist.filter _ (List.Sublist.map _ (List.Sublist.filter _ sub))

theorem missed_contact {M : List (Edge w)} {x y : Fin w} (yw : y∈W)
    (ne : x≠y) (dead : ¬(debitForest (Edge.graphComplete w) M).Adj x y) :
    y∈targetsInto M W x := by
  obtain ⟨e,em,pair⟩ := Graph.adj_complete.mpr ne
  have used : e∈M := by
    apply Classical.byContradiction
    intro free
    exact dead ⟨e,List.mem_filter.mpr ⟨em,by simp [free]⟩,pair⟩
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨used,?_⟩,?_⟩,
    decide_eq_true yw⟩
  · exact decide_eq_true (pair.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1))
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [other]
  simp [other,Ne.symm e.low_ne_high]

theorem resumed_invoice {root : Fin T.order} {tag : Fin T.order→Bool} {M : List (Edge w)}
    {name : Fin w} {L : List (Move d)} {j : Fin d}
    (g : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) M) live)
    (aux later : List (Fin T.order)) (nd : later.Nodup) (into : later⊆aux)
    (core : later⊆T.coreLabels) (tagged : ∀ x∈later,tag x=true)
    (ind : ∀ x,tag x=true→∀ y,tag y=true→¬T.graph.Adj x y)
    (donors : ∀ u∈live,tag u≠true→g.image u∈W)
    (apart : name∉W)
    (invoice : ∀ cost,LossTest T root (debitForest (Edge.graphComplete w) M) live g.image name cost →
        omitted L (allowedAt j)≤mass later cost) :
    omitted L (allowedAt j)≤(if name∈live.map g.image then mass later (tipCount T) else 0)
      + mass (targetsInto M W name) (forestLoad (prepay g W (childFee T root aux))) := by
  apply omission_invoice g root aux later nd into core name _ invoice
  intro x xm y ym adj dead
  have yw := donors y ym (fun h => ind x (tagged x xm) y h adj)
  exact ⟨yw,missed_contact yw (fun eq => apart (eq.symm ▸ yw)) dead⟩

variable {E E' : List (Edge w)} {clip clip' book book' : List (Fin w×Nat)}

theorem Billed.add (a : Billed Q W n b E clip book) (h : Billed Q W n b E' clip' book') :
    Billed Q W n b (E++E') (clip'++clip) (book'++book) := by
  constructor
  · intro x xm
    rw [target_into_append,List.length_append,forestLoad,mass_append_exact,Nat.add_comm]
    exact Nat.add_le_add (h.wq x xm) (a.wq x xm)
  · intro x xm
    rw [target_into_append,List.length_append,forestLoad,mass_append_exact,Nat.mul_add,
      Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add (h.ww x xm) (a.ww x xm)
  · intro x xm
    rw [target_into_append,List.length_append,forestLoad,mass_append_exact,Nat.mul_add,
      Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add (h.qw x xm) (a.qw x xm)

theorem Billed.ww_bound (a : Billed Q W n b E clip book)
    (cap : ∀ y,forestLoad clip y≤qStop Q.length+qStop Q.length) (h : 0<qStop Q.length) :
    ∀ y∈W,(targetsInto E W y).length≤2*(qStop Q.length+b) := by
  intro y ym
  apply Nat.le_of_mul_le_mul_left _ h
  apply Nat.le_trans (a.ww y ym)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (cap y))
  rw [←Nat.two_mul]
  exact Nat.le_of_eq (by ac_rfl)

end SpreadMarch
open SpreadMarch Assisted DiffuseOwner ExceptionalSpread SiteInventory
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

abbrev SpreadState.Covered (B : Z.SpreadState A k t) :=
  Billed (spreadLabels Z A) Z.restLabels n (coreBudget n R) B.E B.clip B.book

include r in
theorem spread_receipt_cover {tr} (recpt : SpreadReceipt Z A S B hx tr)
    (prev : B.Covered Z A) : recpt.stop.Covered Z A := by
  unfold SpreadState.Covered
  rw [recpt.spare,recpt.clipInvoice,recpt.invoice]
  apply Billed.add prev
  have ⟨_,sub,_,count,_,_⟩ := lead_rates Z A S r hx
  have xu := label_sub Z A.M .spread hx
  have prof := Z.exceptional_profile r.scale r.ok A.peel.remain x xu
  have live : finalLive [] (occ Z A S hx)=(leads Z A S hx).reverse := by
    simp only [occ,finalLive,List.map_reverse,List.append_nil,spread_move_sites]
  apply bill_frame _ _ _ _ count prof.2.2.2
  · intro u um uq
    rw [finalLive,List.append_nil,List.map_reverse,List.mem_reverse] at um
    have alt := (roster_split _ u).mp um
    rw [occ,spread_sample_sites] at alt
    exact alt.resolve_right (fun h => r.rates.apart _ (recpt.donor u h).1 uq)
  · intro u um
    exact ((A.M.original x xu).bounds u ((S.source x hx).support
      (List.mem_append_left _ (of_decide_eq_true (List.mem_filter.mp um).2)))).2.2
  · rw [live];exact List.Subset.trans (List.reverse_perm _).subset sub
open RegularGreedy
variable {T : Tree} {E before : List (Edge (m+1+p))} {Q W wBan : List (Fin (m+1+p))}
    {lead later : List (Fin T.order)} {tag : Fin T.order→Bool}
    {floor oc core cLoss dLoss : Nat} {root : Fin T.order}

/-- Apply the actual physical greedy continuation and append its
distinct newly paid original edges to the true Layout history.
The old sample maps are read in place, not reinstalled. -/
theorem EarlyRun.resume_spread_invoice
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits before)
    (f : PartialEmbedding T.graph (debitForest Z.hostGraph E)
      (finalLive [] (spreadMoves lead tag)))
    (nd : (lead++later).Nodup)
    (ordered : (lead++later).Pairwise (fun u v => T.graph.depth root u≤T.graph.depth root v))
    (cImage : ∀ u∈lead.filter tag,f.image u∈Q)
    (dImage : ∀ u∈donorSites (spreadMoves lead tag),f.image u∈W)
    (room : Assisted.Room Q W [] wBan floor oc core 0 cLoss dLoss 0)
    (size : lead.length+later.length≤core)
    (count : (lead.filter tag).length+(later.filter tag).length≤oc)
    (floor0 : 0<floor)
    (ind : ∀ x,tag x=true→∀ y,tag y=true→¬T.graph.Adj x y)
    (qRate : ∀ y∈W,(targetsInto (outsideOld (Z.internalDebits++before) f) Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto (outsideOld (Z.internalDebits++before) f) W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto (outsideOld (Z.internalDebits++before) f) W y).length≤dLoss)
    (palette : (Q++W)⊆Z.outerLabels)
    (label : Fin d→Fin (m+1+p)) (inj : ∀ x y,label x=label y→x=y)
    (same : Q=(List.finRange d).map label)
    (start : Fin d→Nat) :
    ∃ g : PartialEmbedding T.graph (f.overComplete.ownResidual (Z.internalDebits++before))
      (finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag)),
    ∃ tape : List (Move d),∃ after : List (Edge (m+1+p)),
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits after) ∧
      after.Perm (before++g.payment (PartialEmbedding.resumeOwner (finalLive [] (spreadMoves lead tag)))) ∧
      (∀ u∈finalLive [] (spreadMoves lead tag),g.image u=f.image u) ∧
      (sampled (spreadMoves later tag)).map g.image=tape.map (fun m => label m.host) ∧
      tape.map Move.weight=(sampled (spreadMoves later tag)).map (tipCount T) ∧
      Legal start tape ∧ (∀ e∈tape,floor≤e.allowed.length ∧ e.allowed.Nodup) ∧
      (∀ u∈sampled (spreadMoves later tag),g.image u∈Q) ∧
      (∀ u∈donorSites (spreadMoves later tag),g.image u∈W ∧ g.image u∉wBan) ∧
      ∀ j,label j∈Q→∀ cost,LossTest T root (f.overComplete.ownResidual (Z.internalDebits++before))
        (finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag)) g.image (label j) cost →
        omitted tape (allowedAt j)≤mass (sampled (spreadMoves later tag)) cost := by
  obtain ⟨C,room',addresses,exactC⟩ :=
    resume_spread_core f nd ordered cImage dImage room size count floor0 ind qRate dRate cRate
  obtain ⟨tape,P,split⟩ := C.choose_exact_greedy label inj (tipCount T) Q [] same floor room' exactC start
  obtain ⟨_,legal,weights⟩ := P.readout
  obtain ⟨g,keep,placed,centers,donors,loss⟩ := exact_loss P addresses root
    (by rw [spread_move_sites]; exact (List.pairwise_append.mp ordered).2.1)
    (by simp only [finalLive,List.append_nil,List.map_reverse,spread_move_sites,List.mem_reverse]
        exact (List.pairwise_append.mp ordered).2.2)
  have safe (u : Fin T.order)
      (um : u∈finalLive (finalLive [] (spreadMoves lead tag)) (spreadMoves later tag)) :
      g.image u∈Z.outerLabels := by
    apply palette
    rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse] at um
    rcases um with laterMem|old
    · exact ((roster_split (spreadMoves later tag) u).mp laterMem).elim
        (fun h => List.mem_append_left _ (centers u h)) (fun h => List.mem_append_right _ (donors u h).1)
    · rw [keep u old]
      rw [finalLive,List.map_reverse,List.append_nil,List.mem_reverse] at old
      exact ((roster_split (spreadMoves lead tag) u).mp old).elim
        (fun h => List.mem_append_left _ (cImage u (spread_sample_sites lead tag ▸ h)))
        (fun h => List.mem_append_right _ (dImage u h))
  obtain ⟨after,hist,pay⟩ := run.append_native_resume Z f.overComplete g keep
    (resumed_contains_prefix (lead:=lead) (later:=later) (tag:=tag)) safe
  exact ⟨g,tape,after,hist,pay,keep,placed,weights,legal,split,centers,donors,loss⟩


end BHPT.SmallCore.Regular.Layout
