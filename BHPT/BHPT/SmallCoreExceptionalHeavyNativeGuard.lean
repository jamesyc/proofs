module
public import BHPT.SmallCoreExceptionalHeavyActualRates
public import BHPT.SmallCoreNativeTipReplay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy Regular.Layout.SpreadMarch
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}
variable {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
    {back : List (Edge (m+1+p))} {left : List (Fin k)} {world : Z.HeavyWorld k}

structure GuardTariffs where
  degreeStop : Nat
  degreeBump : Nat
  tipStop : Nat
  tipBump : Nat

structure NativeGuard
    (before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux)
    (back : List (Edge N)) (tariff : GuardTariffs) (baseHeads : Fin N→Nat) (hSlope : Nat)
    (degreeOther tipOther : List (Fin N×Nat)) (left : List (Fin k)) (world : Z.HeavyWorld k) where
  physical : PhysicalGuard Z A C Q W before back left world
  heads : HeadCredit Z A baseHeads hSlope physical
  degreeBook : List (Fin N×Nat)
  tipBook : List (Fin N×Nat)
  degreeExact : degreeBook.Perm (degreeOther++physical.rows.flatMap (fun r=>prepay r.2.map W r.2.tree.coreGraph.degree))
  tipExact : tipBook.Perm (tipOther++physical.rows.flatMap (fun r=>prepay r.2.map W (tipCount r.2.tree)))
  degrees : ∀ y,forestLoad degreeBook y≤tariff.degreeStop+tariff.degreeBump
  tips : ∀ y,forestLoad tipBook y≤tariff.tipStop+tariff.tipBump

namespace NativeGuard
variable {tariff : GuardTariffs} {baseHeads : Fin (m+1+p)→Nat} {hSlope : Nat}
    {degreeOther tipOther : List (Fin (m+1+p)×Nat)}
    (N₀ : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope
      degreeOther tipOther left world)

def mask (size : Nat) : List (Fin N) :=
  world.meter.ban size p++busyForest N₀.degreeBook tariff.degreeStop++busyForest N₀.tipBook tariff.tipStop

include N₀ in
theorem paid_W_bound
    (old : ∀ x∈W,(targetsInto (Z.internalDebits++back) W x).length≤background) :
    ∀ x∈W,(targetsInto (Z.internalDebits++world.paid) W x).length≤
      background+tariff.degreeStop+tariff.degreeBump := by
  have reading := N₀.physical.physical.append_left Z.internalDebits
  rw [←List.append_assoc] at reading
  intro x xW
  rw [(targets_into_perm reading W x).length_eq,target_into_append,List.length_append]
  have rows (L : List (CreditTag k N Q)) :
      (targetsInto (L.flatMap (fun r=>r.2.debit)) W x).length≤
        forestLoad (L.flatMap (fun r=>prepay r.2.map W r.2.tree.coreGraph.degree)) x := by
    induction L with
    | nil => simp [targetsInto,debitTargets,forestLoad,mass]
    | cons r L ih =>
      rw [List.flatMap_cons,List.flatMap_cons,target_into_append,List.length_append]
      rw [show forestLoad (_++_) x=_ from mass_append_exact _ _ _]
      exact Nat.add_le_add (DonorMeters.paid_targets_le_core_degree_book r.2.map r.2.core W W _ xW) ih
  have rate := rows N₀.physical.rows
  have physical := old x xW
  have balance := DonorMeters.forestLoad_perm N₀.degreeExact x
  rw [show forestLoad (_++_) x=_ from mass_append_exact _ _ _] at balance
  change forestLoad N₀.degreeBook x=forestLoad degreeOther x+
    forestLoad (N₀.physical.rows.flatMap (fun r=>prepay r.2.map W r.2.tree.coreGraph.degree)) x at balance
  have caps := N₀.degrees x
  omega

/-- Post-heavy and post-light receipts enter the identical physical
credit ledger. Chronology and source image, not a greedy-policy detail,
control the native invoices. -/
structure PostNative (J : Z.HeavyDatedJob T) (old new : Z.HeavyWorld k)
    (Q W ban : List (Fin N)) where
  embedding : PartialEmbedding T.graph (J.seed.ownResidual (Z.internalDebits++old.paid)) J.fullLive
  fixed : ∀ u∈J.old,embedding.image u=J.seed.image u
  centers : ∀ s∈J.originalSelected,embedding.image s∈Q
  donors : ∀ u∈donorSites J.todo,embedding.image u∈W ∧ embedding.image u∉ban
  tape : new.paid.Perm (old.paid++embedding.payment (PartialEmbedding.resumeOwner J.old))
  headLoad : ∀ x,new.loads x=old.loads x+
    forestLoad (J.originalSelected.map (fun u=>(embedding.image u,tipCount T u))) x

namespace PostNative
variable {T : Tree} {J : Z.HeavyDatedJob T} {old new : Z.HeavyWorld k}
    {ban : List (Fin (m+1+p))} (Nw : PostNative Z J old new Q W ban)

noncomputable def suffix :
    PartialEmbedding T.graph (J.seed.ownResidual (Z.internalDebits++old.paid)) (J.todo.map Prod.fst) where
  image := Nw.embedding.image
  injectiveOn := fun a b e => Nw.embedding.injectiveOn
    (HeavyDatedJob.Receipt.todo_to_live Z (J:=J) _ a)
    (HeavyDatedJob.Receipt.todo_to_live Z (J:=J) _ b) e
  adjacent := fun a b e => Nw.embedding.adjacent
    (HeavyDatedJob.Receipt.todo_to_live Z (J:=J) _ a)
    (HeavyDatedJob.Receipt.todo_to_live Z (J:=J) _ b) e

theorem suffix_names : (J.todo.map Prod.fst).Nodup := by
  have all := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  change (J.todo.reverse.map Prod.fst++J.old).Nodup at all
  have h := (List.nodup_append.mp all).1
  rw [List.map_reverse] at h
  exact (List.reverse_perm _).nodup_iff.mp h

theorem suffix_invoice (K : List (Fin N)) (price : Fin T.order→Nat) :
    (prepay Nw.embedding K price).Perm (prepay (Nw.suffix Z) K price++prepay J.seed K price) := by
  have span : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
    change (J.todo.reverse.map Prod.fst++J.old).Perm _
    exact ((List.reverse_perm _).map _).append_right _
  exact DonorMeters.prepay_original_append Nw.embedding J.seed (Nw.suffix Z) K price span Nw.fixed (fun _ _=>rfl)

theorem suffix_Q (off : ∀ x∈W,x∉Q) :
    prepay (Nw.suffix Z) Q (tipCount T)=J.originalSelected.map (fun u=>(Nw.embedding.image u,tipCount T u)) := by
  unfold prepay
  change (((J.todo.map Prod.fst).filter (fun u=>decide (Nw.embedding.image u∈Q))).map _)=_
  rw [←J.selectedExact,sampled,List.filter_map]
  have ff : (J.todo.filter (fun u => decide (Nw.embedding.image u.1∈Q)))= J.todo.filter Prod.snd := by
    apply List.filter_congr
    intro u hu
    cases b : u.2
    · have donor : u.1∈donorSites J.todo :=
        List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [b]⟩,rfl⟩
      simp [off _ (Nw.donors _ donor).1]
    · have seat : u.1∈sampled J.todo :=
        List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,b⟩,rfl⟩
      simp [Nw.centers _ (J.selectedExact ▸ seat)]
  exact congrArg (fun L : List (CoreMove T.order) => (L.map Prod.fst).map
    (fun u=>(Nw.embedding.image u,tipCount T u))) ff

noncomputable def creditAfter (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) : DonorMeters.PhysicalCreditRow Q where
  tree := T
  host := J.seed.ownResidual (Z.internalDebits++old.paid)
  live := J.fullLive
  map := Nw.embedding
  core := fun _ h=>J.fullCore.mem_iff.mp h
  roster := J.originalSelected++J.originalAux
  visible := by
    intro u um uq
    rcases List.mem_append.mp um with new|old
    · have appear : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using new
      rcases (roster_split J.todo u).mp appear with s|d
      · exact List.mem_append_left _ (J.selectedExact ▸ s)
      · exact False.elim (off _ (Nw.donors u d).1 uq)
    · exact List.mem_append_right _ (oldQ u old (Nw.fixed u old ▸ uq))

end PostNative

def passiveLabels (Q W : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun x=>decide (x∉Q ∧ x∉W))

noncomputable def passiveBill (Q W : List (Fin N)) (L : List (CreditTag k N Q)) :=
  L.flatMap fun r=>prepay r.2.map (passiveLabels Q W) r.2.tree.coreGraph.degree

inductive QuoteAxis | head | degree | tips | fixed

noncomputable def quoteFor (Q W : List (Fin N)) (read : QuoteAxis)
    (r : DonorMeters.PhysicalCreditRow Q) : List (Fin N×Nat) :=
  match read with
  | .head => pricedHeadRow r
  | .degree => prepay r.map W r.tree.coreGraph.degree
  | .tips => prepay r.map W (tipCount r.tree)
  | .fixed => prepay r.map (passiveLabels Q W) r.tree.coreGraph.degree

set_option maxHeartbeats 2300000 in
theorem advanceOriginalAll {i : Fin k} {I : List (Fin k)} {later : Z.HeavyWorld k}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    (Nw : PostNative Z (jobs Z A C i) world later Q W (old.mask Z A size))
    (debt : later.meter.incidences.Perm ((prepay (Nw.suffix Z) W
       (DonorMeters.incidenceCost (trees i) ((jobs Z A C i).originalSelected++(jobs Z A C i).originalAux)))++world.meter.incidences))
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    ∃ out : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I later,
      out.degreeBook=prepay (Nw.suffix Z) W (trees i).coreGraph.degree++old.degreeBook ∧
      out.tipBook=prepay (Nw.suffix Z) W (tipCount (trees i))++old.tipBook ∧
      (passiveBill Q W out.physical.rows).Perm (passiveBill Q W old.physical.rows) := by
  let J := jobs Z A C i
  let T := trees i
  let next := Nw.creditAfter Z (before i) off
  let oldRow := HeavyDatedJob.Receipt.creditBefore Z (J:=J) (before i)
  let deltaD := prepay (Nw.suffix Z) W T.coreGraph.degree
  let deltaT := prepay (Nw.suffix Z) W (tipCount T)
  let hs := J.originalSelected.map (fun u=>(Nw.embedding.image u,tipCount T u))
  have moveBook (key : QuoteAxis) :
      (quoteFor Q W key next).Perm
        ((match key with | .head=>hs | .degree=>deltaD | .tips=>deltaT | .fixed=>[])++quoteFor Q W key oldRow) := by
    cases key
    · have read := Nw.suffix_invoice Z Q (tipCount T)
      rw [Nw.suffix_Q Z off] at read
      exact read
    · exact Nw.suffix_invoice Z W T.coreGraph.degree
    · exact Nw.suffix_invoice Z W (tipCount T)
    · have read := Nw.suffix_invoice Z (passiveLabels Q W) T.coreGraph.degree
      have no : prepay (Nw.suffix Z) (passiveLabels Q W) T.coreGraph.degree=[] := by
        have h : ((J.todo.map Prod.fst).filter (fun u=>decide ((Nw.suffix Z).image u∈passiveLabels Q W)))=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu
          obtain ⟨entered,empty⟩ := List.mem_filter.mp hu
          have outside := of_decide_eq_true (List.mem_filter.mp (of_decide_eq_true empty)).2
          rcases (roster_split J.todo u).mp entered with sel|donor
          · exact outside.1 (Nw.centers _ (J.selectedExact ▸ sel))
          · exact outside.2 (Nw.donors _ donor).1
        unfold prepay
        rw [h,List.map_nil]
      rw [no] at read
      exact read
  have qualified : ∀ u∈next.roster,hSlope*next.tree.coreGraph.degree u≤tipCount next.tree u :=
    old.heads.scaled _ (old.physical.unseated i List.mem_cons_self)
  obtain ⟨Gd,valid,quotes⟩ := PhysicalGuard.replaceCreditMeasuredFamily Z A old.physical fresh later next
    _ _ Nw.tape debt (PartialEmbedding.payment_append_native J.seed Nw.embedding (J.oldInFull Z) Nw.fixed)
    (Nw.suffix_invoice Z W (DonorMeters.incidenceCost T (J.originalSelected++J.originalAux)))
    (good:=fun r=>∀ u∈r.2.roster,hSlope*r.2.tree.coreGraph.degree u≤tipCount r.2.tree u)
    old.heads.scaled qualified (quoteFor Q W) (fun key=>match key with | .head=>hs | .degree=>deltaD | .tips=>deltaT | .fixed=>[])
    moveBook
  have folded {α : Type} {rest books delta old new : List α}
      (fund : books.Perm (rest++old)) (eq : new.Perm (delta++old)) :
      (delta++books).Perm (rest++new) := by
    have add := fund.append_left delta
    have swap := (List.perm_append_comm (l₁:=delta) (l₂:=rest)).append_right old
    have swap' : (delta++(rest++old)).Perm (rest++(delta++old)) := by
      simpa only [List.append_assoc] using swap
    exact add.trans (swap'.trans (eq.symm.append_left rest))
  have donors (u : Fin T.order) (um : u∈J.todo.map Prod.fst) (hw : (Nw.suffix Z).image u∈W) :
      u∈donorSites J.todo := by
    rcases (roster_split J.todo u).mp um with sel|hd
    · exact False.elim (off _ hw (Nw.centers _ (J.selectedExact ▸ sel)))
    · exact hd
  have paidHead : HeadCredit Z A baseHeads hSlope Gd := by
    refine ⟨valid,?_⟩
    intro x
    have eq := DonorMeters.forestLoad_perm (quotes .head) x
    change forestLoad (Gd.rows.flatMap (fun r=>pricedHeadRow r.2)) x=
      forestLoad (hs++old.physical.rows.flatMap (fun r=>pricedHeadRow r.2)) x at eq
    rw [show forestLoad (_++_) x=_ from mass_append_exact _ _ _] at eq
    change _=forestLoad hs x+forestLoad (old.physical.rows.flatMap (fun r=>pricedHeadRow r.2)) x at eq
    rw [old.heads.load] at eq
    rw [Nw.headLoad]
    change _=baseHeads x+(world.loads x+forestLoad hs x)
    exact eq.trans (by omega)
  refine ⟨⟨Gd,paidHead,deltaD++old.degreeBook,deltaT++old.tipBook,
    folded old.degreeExact (quotes .degree),folded old.tipExact (quotes .tips),?_,?_⟩,rfl,rfl,quotes .fixed⟩
  · exact DonorMeters.prepay_caps (Nw.suffix Z) W (PostNative.suffix_names Z (J:=J))
      old.degreeBook T.coreGraph.degree tariff.degreeStop tariff.degreeBump old.degrees
      (fun u um hw=>degreeRoom u (donors u um hw))
      (fun u um hw h=> (Nw.donors u (donors u um hw)).2 (List.mem_append_left _ (List.mem_append_right _ h)))
  · exact DonorMeters.prepay_caps (Nw.suffix Z) W (PostNative.suffix_names Z (J:=J))
      old.tipBook (tipCount T) tariff.tipStop tariff.tipBump old.tips
      (fun u um hw=>tipRoom u (donors u um hw))
      (fun u um hw h=> (Nw.donors u (donors u um hw)).2 (List.mem_append_right _ h))

set_option maxHeartbeats 2300000 in
theorem advanceOriginalExact {i : Fin k} {I : List (Fin k)} {later : Z.HeavyWorld k}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    (Nw : PostNative Z (jobs Z A C i) world later Q W (old.mask Z A size))
    (debt : later.meter.incidences.Perm ((prepay (Nw.suffix Z) W
       (DonorMeters.incidenceCost (trees i) ((jobs Z A C i).originalSelected++(jobs Z A C i).originalAux)))++world.meter.incidences))
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    ∃ out : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I later,
      out.degreeBook=prepay (Nw.suffix Z) W (trees i).coreGraph.degree++old.degreeBook ∧
      out.tipBook=prepay (Nw.suffix Z) W (tipCount (trees i))++old.tipBook := by
  obtain ⟨out,deg,tips,_⟩ := advanceOriginalAll Z A old fresh off size Nw debt degreeRoom tipRoom
  exact ⟨out,deg,tips⟩

set_option maxHeartbeats 2300000 in
theorem advanceOriginal {i : Fin k} {I : List (Fin k)} {later : Z.HeavyWorld k}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    (Nw : PostNative Z (jobs Z A C i) world later Q W (old.mask Z A size))
    (debt : later.meter.incidences.Perm ((prepay (Nw.suffix Z) W
       (DonorMeters.incidenceCost (trees i) ((jobs Z A C i).originalSelected++(jobs Z A C i).originalAux)))++world.meter.incidences))
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    Nonempty (NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I later) := by
  obtain ⟨out,_,_⟩ := advanceOriginalExact Z A old fresh off size Nw debt degreeRoom tipRoom
  exact ⟨out⟩

set_option maxHeartbeats 1300000 in
theorem advanceHeavyAll {i : Fin k} {I : List (Fin k)} {floor : Nat}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=old.mask Z A size) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor))
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    let r := row.paid
    ∃ next : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩,
      next.degreeBook=prepay (r.newOriginal Z) W (trees i).coreGraph.degree++old.degreeBook ∧
      next.tipBook=prepay (r.newOriginal Z) W (tipCount (trees i))++old.tipBook ∧
      (passiveBill Q W next.physical.rows).Perm (passiveBill Q W old.physical.rows) := by
  let r := row.paid
  let later : Z.HeavyWorld k :=
    ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩
  let native : PostNative Z (jobs Z A C i) world later Q W (old.mask Z A size) :=
    ⟨r.placement,r.preserved,fun u um=>(r.centers u um).1,r.donors,r.exact,
      fun x=>by rw [show later.loads x=final world.loads r.bill x from rfl,final_bill_sum,
        exact_mapped_bill r.bill _ _ _ r.readback r.charged]⟩
  exact advanceOriginalAll Z A old fresh off size native (.refl _) degreeRoom tipRoom

set_option maxHeartbeats 1300000 in
theorem advanceHeavyExact {i : Fin k} {I : List (Fin k)} {floor : Nat}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=old.mask Z A size) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor))
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    let r := row.paid
    ∃ next : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩,
      next.degreeBook=prepay (r.newOriginal Z) W (trees i).coreGraph.degree++old.degreeBook ∧
      next.tipBook=prepay (r.newOriginal Z) W (tipCount (trees i))++old.tipBook := by
  obtain ⟨next,deg,tips,_⟩ := advanceHeavyAll Z A old fresh off size row degreeRoom tipRoom
  exact ⟨next,deg,tips⟩

set_option maxHeartbeats 1300000 in
theorem advanceHeavy {i : Fin k} {I : List (Fin k)} {floor : Nat}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=old.mask Z A size) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor))
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    let r := row.paid
    Nonempty (NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩) := by
  obtain ⟨next,_,_⟩ := advanceHeavyExact Z A old fresh off size row degreeRoom tipRoom
  exact ⟨next⟩

include N₀ in
theorem forward_rate (size bg : Nat)
    (old : ∀ x∈W,(targetsInto (Z.internalDebits++back) Q x).length≤bg)
    (tiny : 1000000*bg≤size)
    (caps : world.meter.Caps size p) :
    ∀ x∈W,(targetsInto (Z.internalDebits++world.paid) Q x).length≤size/10000 := by
  have tape := N₀.physical.physical.append_left Z.internalDebits
  rw [←List.append_assoc] at tape
  have rows {α : Type} (f : DonorMeters.PhysicalCreditRow Q→List α) :
      (N₀.physical.rows.map Prod.snd).flatMap f=N₀.physical.rows.flatMap (fun r=>f r.2) := by
    rw [List.flatMap_map]
  have cost := DonorMeters.physical_credit_ledger (N₀.physical.rows.map Prod.snd)
    (Z.internalDebits++back) (Z.internalDebits++world.paid) world.meter
    (by rwa [rows]) (by rw [rows]; exact N₀.physical.budget)
  intro x xW
  have k := Nat.le_trans (cost x xW) (Nat.add_le_add (old x xW) (caps.degree x))
  omega

include N₀ in
theorem reverse_rate (size : Nat) (slope : hSlope=10^200)
    (outside : ∀ x∈Q,10^100*(targetsInto (Z.internalDebits++back) W x).length≤size)
    (quotes : ∀ x∈Q,baseHeads x+world.loads x≤10^41*size) :
    ∀ x∈Q,(targetsInto (Z.internalDebits++world.paid) W x).length≤size/10^90 := by
  intro x xm
  have s := N₀.heads.actual_scaled_rate Z A x xm
  rw [slope] at s
  let billed := (targetsInto (Z.internalDebits++world.paid) W x).length
  let ambient := (targetsInto (Z.internalDebits++back) W x).length
  have outside' : 10^100*ambient≤size := outside x xm
  have h : 10^110*(10^90*billed)≤10^110*size := by
    calc
      10^110*(10^90*billed)=10^200*billed := by rw [←Nat.mul_assoc,←Nat.pow_add]
      _ ≤ 10^200*ambient+(baseHeads x+world.loads x) := by
        have s' : 10^200*billed≤10^200*ambient+baseHeads x+world.loads x := s
        simpa only [Nat.add_assoc] using s'
      _ ≤ 10^100*size+10^41*size := by
        have q := Nat.mul_le_mul_left (10^100) outside'
        rw [←Nat.mul_assoc,←Nat.pow_add] at q
        exact Nat.add_le_add q (quotes x xm)
      _ = (10^100+10^41)*size := (Nat.add_mul _ _ _).symm
      _ ≤ 10^110*size := Nat.mul_le_mul_right _ (by decide +kernel)
  have e := Nat.le_of_mul_le_mul_left h (by decide +kernel)
  apply (Nat.le_div_iff_mul_le (by decide +kernel)).mpr
  rwa [Nat.mul_comm]

include N₀ in
theorem mask_room (size d : Nat)
    (big : 1000000≤size) (dsmall : d≤size)
    (inc : 10000000000*mass world.meter.incidences Prod.snd≤size*size)
    (child : mass world.meter.selectedChildren Prod.snd≤10009*size*size)
    (spread : mass world.meter.spreadChildren Prod.snd≤101*p*d)
    (degreePos : 0<tariff.degreeStop) (tipPos : 0<tariff.tipStop)
    (degreeMass : mass N₀.degreeBook Prod.snd≤tariff.degreeStop*(W.length/20))
    (tipMass : mass N₀.tipBook Prod.snd≤tariff.tipStop*(W.length/20))
    (bank : 10000*size≤W.length) : 5*(N₀.mask Z A size).length≤W.length := by
  have cap := DonorMeters.donor_masks_size world.meter size p d big dsmall inc child spread
  have d := tip_mask_room _ degreePos degreeMass
  have t := tip_mask_room _ tipPos tipMass
  simp only [mask,List.length_append]
  omega

noncomputable def visible_rates {size a μ : Nat} {aux : Fin k→List (Fin N×Nat)} {ix : List (Fin k)}
    (Gm : HeavyInitialGeometry Z A size Q W C a μ aux ix) (i : Fin k)
    (oc core dLoss fLoss bgForward bgDegree : Nat)
    (qlen : Q.length=size) (bank : 10000*size≤W.length) (coreFit : 1000*core≤W.length)
    (injectFit : 100*(oc+(A.date i).aux.length)≤size)
    (donorFit : 5*(N₀.mask Z A size).length≤W.length)
    (donorLoss : 4*dLoss≤W.length) (auxLoss : fLoss≤size/10^40)
    (apart : ∀ y∈W,y∉Q) (qn : Q.Nodup) (wn : W.Nodup)
    (visibility : ∀ u∈(A.date i).later,(visibleNeighbors (T:=trees i) (old:=(A.date i).aux) u).length≤10^30+3)
    (cap : (A.date i).donors.length+(A.date i).later.length≤core)
    (spots : (A.date i).selected.length≤oc)
    (ambientForward : ∀ x∈W,(targetsInto (Z.internalDebits++back) Q x).length≤bgForward)
    (forwardTiny : 1000000*bgForward≤size)
    (ambientDegree : ∀ x∈W,(targetsInto (Z.internalDebits++back) W x).length≤bgDegree)
    (degreeAllowed : bgDegree+tariff.degreeStop+tariff.degreeBump≤dLoss)
    (ambientReverse : ∀ x∈Q,10^100*(targetsInto (Z.internalDebits++back) W x).length≤size)
    (headPrice : hSlope=10^200) (headLoad : ∀ x∈Q,baseHeads x+world.loads x≤10^41*size)
    (headRoom : size/10^90≤dLoss) (headRare : size/10^90≤fLoss)
    (passive : ∀ u∈(A.date i).aux,(A.image i).image u∉Q→
      (targetsInto (Z.internalDebits++world.paid) W ((A.image i).image u)).length≤fLoss)
    (caps : world.meter.Caps size p) :
    VisibleWorldRates Z A size Q W world i := by
  let cLoss := size/10000
  have dc : ∀ x∈W,(targetsInto (Z.internalDebits++world.paid) W x).length≤dLoss :=
    fun x xm=>Nat.le_trans (N₀.paid_W_bound Z A ambientDegree x xm) degreeAllowed
  have rc := N₀.reverse_rate Z A size headPrice ambientReverse headLoad
  exact VisibleWorldRates.from_actual Z A size oc core (N₀.mask Z A size) cLoss dLoss fLoss
    qlen (by have := Gm.big; omega) bank coreFit injectFit donorFit (by dsimp [cLoss];omega)
    donorLoss auxLoss apart qn wn visibility cap spots
    (N₀.forward_rate Z A size bgForward ambientForward forwardTiny caps)
    dc (fun x h=>Nat.le_trans (rc x h) headRoom)
    (fun u h=>by
      by_cases seen : (A.image i).image u ∈ Q
      · exact Nat.le_trans (rc _ seen) headRare
      · exact passive u h seen)
    (fun _ h=>List.mem_append_left _ (List.mem_append_left _ h))

include N₀ in
theorem passive_rate {x : Fin N} (awayQ : x∉Q) (awayW : x∉W) :
    (targetsInto (Z.internalDebits++world.paid) W x).length≤
      (targetsInto (Z.internalDebits++back) W x).length+forestLoad (passiveBill Q W N₀.physical.rows) x := by
  have reading := N₀.physical.physical.append_left Z.internalDebits
  rw [←List.append_assoc] at reading
  rw [(targets_into_perm reading W x).length_eq,target_into_append,List.length_append]
  apply Nat.add_le_add_left
  have xm : x∈passiveLabels Q W := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨awayQ,awayW⟩⟩
  let L := N₀.physical.rows
  change (targetsInto (L.flatMap (fun r=>r.2.debit)) W x).length≤forestLoad (passiveBill Q W L) x
  have each (L : List (CreditTag k N Q)) :
      (targetsInto (L.flatMap (fun r=>r.2.debit)) W x).length≤forestLoad (passiveBill Q W L) x := by
    induction L with
    | nil => simp [targetsInto,debitTargets,forestLoad,mass,passiveBill]
    | cons r L ih =>
      rw [List.flatMap_cons,target_into_append,List.length_append]
      change _≤forestLoad (prepay r.2.map (passiveLabels Q W) r.2.tree.coreGraph.degree++passiveBill Q W L) x
      rw [show forestLoad (_++_) x=_ from mass_append_exact _ _ _]
      exact Nat.add_le_add (DonorMeters.paid_targets_le_core_degree_book r.2.map r.2.core W
        (passiveLabels Q W) _ xm) ih
  exact each L

end NativeGuard
end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
