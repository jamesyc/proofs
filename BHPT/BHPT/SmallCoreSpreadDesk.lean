module
public import BHPT.SmallCoreSpreadLedger

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

def SpreadState.ledger (B : Z.SpreadState A k t) : SpreadMarch.Ledger N :=
  ⟨B.tips,B.clip,B.child.aux,B.child.sel⟩

theorem SpreadState.balance :
    (B.ledger Z A).Balance n d₀ p A.U.length k b₀ Z.restLabels.length t :=
  ⟨⟨B.journal.tCap,B.clipCap,B.valid.aCap,B.valid.sCap⟩,
    B.journal.tMass,B.clipMass,B.valid.aMass,B.valid.sMass⟩

structure SpreadDesk (k : Nat) where
  before : List (Edge N)
  E : List (Edge N)
  book : List (Fin N×Nat)
  ledger : SpreadMarch.Ledger N
  stage : Z.EarlyRun Z.hostGraph Z.internalDebits before
  oldBill : before.Perm (A.last++E)
  accounts : ledger.Balance n d₀ p A.U.length k b₀ Z.restLabels.length d₀
  cover : Billed Q W n b₀ E ledger.clip book
  cap : ∀ y∈Q,forestLoad book y≤200*p

variable (B₁ : Z.SpreadDesk A k)
noncomputable abbrev avoidNow := B₁.ledger.ban n d₀ p A.U.length
abbrev donorLoss (h b d : Nat) := (h/10+b)+2*(qStop d+b)

include r in
theorem resume_room (i : Z.SpreadID A) :
    Assisted.Room Q W [] (avoidNow Z A B₁) (spreadFloor d₀) q₀ b₀ 0 (q₀+q₀)
      (donorLoss Z.restLabels.length b₀ d₀) 0 := by
  have a := r.rates
  have big := a.positive
  have dp := a.active
  have scale := a.scale
  have mp : 0<A.U.length := List.length_pos_of_mem (label_sub Z A.M .spread i.property)
  have ban := SpreadMarch.Ledger.ban_bound B₁.accounts a.order big mp dp scale (Nat.le_refl _)
  refine ⟨?_,?_,a.apart,a.qnd,a.wnd⟩
  · simp only [List.length_nil,spreadFloor,qStop];omega
  unfold avoidNow donorLoss qStop
  omega

include r in
theorem resume_rates {M : List (Edge N)} (sub : M.Sublist (Z.internalDebits++B₁.before)) :
    (∀ y∈W,(targetsInto M Q y).length≤q₀+q₀) ∧
    (∀ y∈W,(targetsInto M W y).length≤donorLoss Z.restLabels.length b₀ d₀) ∧
    (∀ y∈Q,(targetsInto M W y).length≤donorLoss Z.restLabels.length b₀ d₀) := by
  have a := r.rates
  have big := a.positive
  have dp := a.active
  have scale := a.scale
  have fee (Y : List (Fin N)) (y) : (targetsInto M Y y).length≤
      (targetsInto (Z.internalDebits++A.last) Y y).length+(targetsInto B₁.E Y y).length := by
    apply Nat.le_trans (target_sub sub Y y).length_le
    rw [(targets_into_perm (B₁.oldBill.append_left _) Y y).length_eq,
      ←List.append_assoc,target_into_append,List.length_append]
    exact Nat.le_refl _
  refine ⟨?_,?_,?_⟩
  · intro y yw
    apply Nat.le_trans (fee Q y)
    rw [Z.native_spread_stock A r.real dp y yw,List.length_nil,Nat.zero_add]
    exact Nat.le_trans (B₁.cover.wq y yw) (B₁.accounts.clip y)
  · intro y yw
    exact Nat.le_trans (fee W y) (Nat.add_le_add (r.init y yw)
      (B₁.cover.ww_bound B₁.accounts.clip (by unfold qStop;omega) y yw))
  intro y yq
  apply Nat.le_trans (fee W y)
  rw [Z.native_spread_reverse_stock A yq r.real dp,List.length_nil,Nat.zero_add]
  apply Nat.le_of_mul_le_mul_left _ r.scale.npos
  apply Nat.le_trans (B₁.cover.qw y yq)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show 100*b₀≤n by have := a.spill;omega))
  exact Nat.mul_le_mul_left _ (Nat.le_trans (B₁.cap y yq) (by unfold donorLoss;omega))

noncomputable abbrev mids := (S.timeline x hx).middle
noncomputable abbrev nowSites := (mids Z A S hx).filter (sampleMarker Z A S hx)
noncomputable abbrev bothSites := centers Z A S hx++nowSites Z A S hx
noncomputable abbrev still := spreadMoves (mids Z A S hx) (sampleMarker Z A S hx)
noncomputable abbrev fullLive := finalLive (finalLive [] (occ Z A S hx)) (still Z A S hx)
noncomputable abbrev spreadRoot := (A.M.original x (label_sub Z A.M .spread hx)).root
noncomputable abbrev auxList := (S.source x hx).sample++(S.source x hx).extra

theorem full_live_perm : (fullLive Z A S hx).Perm (leads Z A S hx++mids Z A S hx) := by
  simp only [fullLive,still,occ,finalLive,List.map_reverse,List.append_nil,spread_move_sites]
  rw [←List.reverse_append]
  exact List.reverse_perm _

theorem both_sites_perm : (bothSites Z A S hx).Perm (auxList Z A S hx) :=
  (S.timeline x hx).sampleExact.append (S.timeline x hx).auxExact

include r in
theorem middle_account {live : List (Fin (Z.exceptionalFamily x).order)}
    (sub : live⊆fullLive Z A S hx) (nd : live.Nodup) :
    SpreadMarch.Ledger.Account (Z.exceptionalFamily x) live (auxList Z A S hx)
      (S.source x hx).chosen n p A.U.length b₀ k := by
  have xu := label_sub Z A.M .spread hx
  have prof := Z.exceptional_profile r.scale r.ok A.peel.remain x xu
  let J := S.source x hx
  have core : live⊆(Z.exceptionalFamily x).coreLabels := fun _ hm =>
    (S.timeline x hx).core.mem_iff.mp (List.mem_append_left _ ((full_live_perm Z A S hx).subset (sub hm)))
  have nds := List.nodup_append.mp J.distinct
  refine ⟨nd,core,prof.1,r.sourceSize x hx,prof.2.2.2,
    fun u um => r.sourceTip x hx u (core um),nds.1,nds.2.1,?_,?_⟩
  · have a := J.auxWeight.2
    have lt := Nat.div_le_self p AuxiliaryJ
    change mass (J.sample++J.extra) _≤_
    omega
  have a := J.chosenWeight.2
  have s := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
  have act := r.rates.active
  rw [show Z.exceptionPassive.length=p by simp [exceptionPassive]] at a
  change mass J.chosen _≤_
  omega

theorem joined_nd : (leads Z A S hx++mids Z A S hx).Nodup :=
  (List.nodup_append.mp ((S.timeline x hx).core.nodup_iff.mpr ((List.nodup_finRange _).filter _))).1

include r in
theorem site_count : (centers Z A S hx).length+(nowSites Z A S hx).length≤q₀ := by
  have xu := label_sub Z A.M .spread hx
  let J := S.source x hx
  let L := J.sample++J.extra
  have unit := DegreeLedger.sum_map_le L (fun _ => 10^50) (tipCount (Z.exceptionalFamily x))
    (fun u h => ((A.M.original x xu).bounds u (J.support (List.mem_append_left _ h))).1)
  change mass L (fun _ => 10^50)≤mass L (tipCount (Z.exceptionalFamily x)) at unit
  rw [mass_const] at unit
  have fit : mass L (tipCount (Z.exceptionalFamily x))≤100*p+p/AuxiliaryJ := J.auxWeight.2
  have lt := Nat.div_le_self p AuxiliaryJ
  have a := r.rates.active
  rw [←List.length_append]
  change (bothSites Z A S hx).length≤_
  rw [(both_sites_perm Z A S hx).length_eq]
  change L.length≤_
  unfold qStop
  omega

theorem label_get : Q=(List.finRange d₀).map (Q).get := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp

variable {tr : List (Fin (m+1+p))} (C : SpreadReceipt Z A S B hx tr)
local notation "T₀" => (Z.exceptionalFamily x)

noncomputable abbrev deskLoad := fun i : Fin d₀ => forestLoad B₁.book ((Q).get i)
noncomputable abbrev midCharge (f : Fin (T₀).order→Fin N) :=
  (bothSites Z A S hx).map (fun u => (f u,tipCount T₀ u))

structure MiddleReceipt {tr : List (Fin (m+1+p))} (C : SpreadReceipt Z A S B hx tr) where
  out : PartialEmbedding (T₀).graph Z.hostGraph (fullLive Z A S hx)
  tape : List (Move d₀)
  after : List (Edge N)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits after
  pay : after.Perm (B₁.before++out.payment (PartialEmbedding.resumeOwner (finalLive [] (occ Z A S hx))))
  keep : ∀ u∈finalLive [] (occ Z A S hx),out.image u=C.f.image u
  place : (nowSites Z A S hx).map out.image=tape.map (fun m => (Q).get m.host)
  price : tape.map Move.weight=(nowSites Z A S hx).map (tipCount T₀)
  legal : Legal (deskLoad Z A B₁) tape
  supply : ∀ e∈tape,spreadFloor d₀≤e.allowed.length ∧ e.allowed.Nodup
  center : ∀ u∈bothSites Z A S hx,out.image u∈Q
  donor : ∀ u∈fullLive Z A S hx,u∉bothSites Z A S hx→out.image u∈W
  guard : ∀ u∈(still Z A S hx).reverse.map Prod.fst,out.image u∈W→out.image u∉avoidNow Z A B₁
  loss : ∀ j,LossLog (targetsInto (Z.internalDebits++B₁.before) W ((Q).get j)) p j
    (midCharge Z A S hx out.image)
    (prepay out W (childFee T₀ (spreadRoot Z A hx) (auxList Z A S hx))) ((Q).get j) tape

include r in
theorem resume_offer : Nonempty (MiddleReceipt Z A S B hx B₁ C) := by
  let P := sampleMarker Z A S hx
  let O := A.M.original x (label_sub Z A.M .spread hx)
  let J := S.source x hx
  let M := outsideOld (Z.internalDebits++B₁.before) C.f
  have rm := resume_room Z A r B₁ ⟨x,hx⟩
  have ⟨q,d,c⟩ := resume_rates Z A r B₁ (M:=M) List.filter_sublist
  have nd := joined_nd Z A S hx
  have order := (List.pairwise_append.mp (S.timeline x hx).order).1
  have inc : leads Z A S hx++mids Z A S hx⊆(T₀).coreLabels :=
    fun _ h => (S.timeline x hx).core.mem_iff.mp (List.mem_append_left _ h)
  have fit := (Z.exceptional_profile r.scale r.ok A.peel.remain x (label_sub Z A.M .spread hx)).2.2.1
  have size : (leads Z A S hx).length+(mids Z A S hx).length≤b₀ := by
    rw [←List.length_append]; exact Nat.le_trans (nd.length_le_of_subset inc) fit
  have floor : 0<spreadFloor d₀ := by
    have a := r.rates.active; have pp := S.positive; unfold spreadFloor;omega
  have ind : ∀ u,P u=true→∀ v,P v=true→¬(T₀).graph.Adj u v := by
    intro u hu v hv
    exact O.independent u (J.support (List.mem_append_left _ (of_decide_eq_true hu)))
      v (J.support (List.mem_append_left _ (of_decide_eq_true hv)))
  have pal : Q++W⊆Z.outerLabels := by
    intro y hm
    rcases List.mem_append.mp hm with a|a
    · exact List.mem_append_left _ (List.mem_append_left _ (A.peel.remain (label_sub Z A.M .spread a)))
    exact List.mem_append_right _ a
  obtain ⟨g,tape,after,⟨run⟩,pay,keep,place,price,legal,supply,centers',donors,loss⟩ :=
    B₁.stage.resume_spread_invoice Z C.f nd order (fun u um => (C.center u um).1)
      (fun u um => (C.donor u um).1) rm size (site_count Z A S r hx) floor ind q d c pal
      (Q).get (fun i j e => Fin.ext (S.labelND.eq_of_getElem_eq i.isLt j.isLt e))
      (label_get Z A) (deskLoad Z A B₁)
  rw [spread_sample_sites] at place price centers' loss
  have cent (u) (um : u∈bothSites Z A S hx) : g.image u∈Q := by
    rcases List.mem_append.mp um with h|h
    · have z : u∈finalLive [] (occ Z A S hx) := by
        rw [finalLive,List.map_reverse,List.append_nil,List.mem_reverse,occ,spread_move_sites]
        exact (List.mem_filter.mp h).1
      rw [keep u z]; exact (C.center u h).1
    exact centers' u h
  have don (u) (um : u∈fullLive Z A S hx) (ne : u∉bothSites Z A S hx) : g.image u∈W := by
    rw [fullLive,finalLive,List.mem_append,List.map_reverse,List.mem_reverse] at um
    rcases um with a|a
    · apply And.left (donors u _)
      exact ((roster_split _ u).mp a).resolve_left (by
        rw [still,spread_sample_sites];exact fun h => ne (List.mem_append_right _ h))
    rw [keep u a]
    rw [finalLive,List.map_reverse,List.append_nil,List.mem_reverse] at a
    exact (C.donor u (((roster_split _ u).mp a).resolve_left (by
      rw [occ,spread_sample_sites];exact fun h => ne (List.mem_append_left _ h)))).1
  refine ⟨⟨g.overComplete,tape,after,run,pay,keep,place,price,legal,supply,cent,don,?_,?_⟩⟩
  · intro u um uw
    rw [List.map_reverse,List.mem_reverse] at um
    exact (donors u (((roster_split _ u).mp um).resolve_left (by
      rw [still,spread_sample_sites]
      exact fun h => r.rates.apart _ uw (centers' u h)))).2
  intro j
  have qj := List.get_mem Q j
  have inside : nowSites Z A S hx⊆auxList Z A S hx := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have bn := (List.nodup_append.mp nd).2.1.filter P
  have sub : nowSites Z A S hx⊆(T₀).coreLabels := fun _ h =>
    inc (List.mem_append_right _ (List.mem_filter.mp h).1)
  have only (u) (um : u∈fullLive Z A S hx) (neg : P u≠true) : g.image u∈W := by
    apply don u um
    intro h
    exact neg (decide_eq_true ((both_sites_perm Z A S hx).subset h))
  have no := resumed_invoice (M:=M) g (auxList Z A S hx) (nowSites Z A S hx) bn inside sub
    (fun _ h => (List.mem_filter.mp h).2) ind only (fun h => r.rates.apart _ h qj) (loss j qj)
  have small : mass (nowSites Z A S hx) (tipCount T₀)≤101*p := by
    have u := J.auxWeight.2
    have a := Nat.div_le_self p AuxiliaryJ
    apply Nat.le_trans (mass_sub bn (List.nodup_append.mp J.distinct).1 inside _)
    change mass (J.sample++J.extra) _≤_
    omega
  have acc := frame_loss g Q W (bothSites Z A S hx) (auxList Z A S hx)
    (fun u um uq => Classical.byContradiction fun h => r.rates.apart _ (don u um h) uq)
    (fun u h => (O.bounds u (J.support (List.mem_append_left _ ((both_sites_perm Z A S hx).subset h)))).1)
    (spreadRoot Z A hx) _ qj _ _ small no
  exact acc.widen (target_sub List.filter_sublist _ _)

end BHPT.SmallCore.Regular.Layout
