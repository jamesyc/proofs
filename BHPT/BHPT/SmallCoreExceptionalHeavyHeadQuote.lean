module
public import BHPT.SmallCoreExceptionalHeavyPhysicalGuard

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.Receipt
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy Regular.Layout.SpreadMarch
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T}
  {E : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))}
  {i : Fin k} {B : HeavyPairBook k (Fin (m+1+p))} {S : Fin (m+1+p)→Nat} {floor : Nat}
  (Rct : Receipt Z J E Q W qBan wBan i B S floor)

/-- The prospective Q-column at every address changes by precisely
the original selected bill, never by a new charge at an old auxiliary. -/
theorem head_quote_delta (off : ∀ x∈W,x∉Q) :
    (prepay Rct.placement Q (tipCount T)).Perm
      ((Rct.bill.map (fun e=>(e.host,e.weight)))++prepay J.seed Q (tipCount T)) := by
  have span : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
    change (J.todo.reverse.map Prod.fst++J.old).Perm _
    exact ((List.reverse_perm _).map _).append_right _
  have initial := DonorMeters.prepay_original_append Rct.placement J.seed (Rct.newOriginal Z) Q
    (tipCount T) span Rct.preserved (fun _ _=>rfl)
  have same : prepay (Rct.newOriginal Z) Q (tipCount T)=Rct.bill.map (fun e=>(e.host,e.weight)) := by
    rw [exact_mapped_bill _ _ _ _ Rct.readback Rct.charged]
    unfold prepay
    change (((J.todo.map Prod.fst).filter (fun u=>decide (Rct.placement.image u∈Q))).map _)=_
    rw [←J.selectedExact,sampled,List.filter_map]
    have ff : (J.todo.filter (fun u => decide (Rct.placement.image u.1∈Q)))= J.todo.filter Prod.snd := by
      apply List.filter_congr
      intro u hu
      cases tag : u.2
      · have donor : u.1∈donorSites J.todo :=
          List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [tag]⟩,rfl⟩
        have away := off _ (Rct.donors _ donor).1
        simp [away]
      · have seat : u.1∈sampled J.todo :=
          List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,tag⟩,rfl⟩
        have there := (Rct.centers _ (J.selectedExact ▸ seat)).1
        simp [there]
    exact congrArg (fun L : List (CoreMove T.order) => (L.map Prod.fst).map
      (fun u=>(Rct.placement.image u,tipCount T u))) ff
  rwa [same] at initial

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.Receipt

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

noncomputable def pricedHeadRow (row : DonorMeters.PhysicalCreditRow Q) :=
  prepay row.map Q (tipCount row.tree)

/-- Prospective fixed-head degrees of all named original selected
and auxiliary sites, including old auxiliary sites whose adjacent donors
have not yet been placed. The actual selected load is the only change. -/
structure HeadCredit (baseline : Fin N→Nat) (hSlope : Nat)
    (Gd : PhysicalGuard Z A C Q W before back left world) : Prop where
  scaled : ∀ r∈Gd.rows,∀ u∈r.2.roster,hSlope*r.2.tree.coreGraph.degree u≤tipCount r.2.tree u
  load : ∀ x,forestLoad (Gd.rows.flatMap (fun t=>pricedHeadRow t.2)) x=baseline x+world.loads x

namespace HeadCredit
variable {baseline : Fin (m+1+p)→Nat} {hSlope : Nat}

theorem actual_scaled_rate {Gd : PhysicalGuard Z A C Q W before back left world}
    (R : HeadCredit Z A baseline hSlope Gd) :
    ∀ x∈Q,hSlope*(targetsInto (Z.internalDebits++world.paid) W x).length≤
      hSlope*(targetsInto (Z.internalDebits++back) W x).length+baseline x+world.loads x := by
  intro x xQ
  have matchPaid := Gd.physical.append_left Z.internalDebits
  rw [←List.append_assoc] at matchPaid
  have rates :
      ∀ r∈Gd.rows.map Prod.snd,∀ u∈r.roster,hSlope*r.tree.coreGraph.degree u≤tipCount r.tree u := by
    intro r rm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp rm
    exact R.scaled t ht
  have res := DonorMeters.scaled_head_original_ledger (Gd.rows.map Prod.snd) W xQ hSlope rates
    (Z.internalDebits++back) (Z.internalDebits++world.paid)
    (by rw [List.flatMap_map]; exact matchPaid)
  rw [List.flatMap_map] at res
  have read := R.load x
  change forestLoad (Gd.rows.flatMap (fun t=>prepay t.2.map Q (tipCount t.2.tree))) x=_ at read
  rw [read] at res
  omega

set_option maxHeartbeats 1500000 in
theorem advance {i : Fin k} {I : List (Fin k)} {wBan : List (Fin N)} {floor : Nat}
    (Gd : PhysicalGuard Z A C Q W before back (i::I) world)
    (R : HeadCredit Z A baseline hSlope Gd)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=wBan) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor)) :
    let r := row.paid
    ∃ next : PhysicalGuard Z A C Q W before back I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩,
      HeadCredit Z A baseline hSlope next := by
  let next := HeavyDatedJob.Receipt.creditAfter Z row.paid (before i) off
  have nextScale : ∀ u∈next.roster,hSlope*next.tree.coreGraph.degree u≤tipCount next.tree u :=
    R.scaled _ (Gd.unseated i List.mem_cons_self)
  let later : Z.HeavyWorld k :=
    ⟨row.paid.after,row.paid.march,row.paid.nextBook,final world.loads row.paid.bill,row.paid.nextMeter Z world.meter⟩
  obtain ⟨out,valid,eq⟩ := PhysicalGuard.replaceCreditMeasured Z A Gd fresh later next
    _ _ row.paid.exact (.refl _)
    (HeavyDatedJob.Receipt.credit_debit_perm Z row.paid (before i) off)
    (HeavyDatedJob.Receipt.credit_charge_perm Z row.paid (before i) off)
    (good:=fun r=>∀ u∈r.2.roster,hSlope*r.2.tree.coreGraph.degree u≤tipCount r.2.tree u)
    R.scaled nextScale pricedHeadRow _ (HeavyDatedJob.Receipt.head_quote_delta Z row.paid off)
  refine ⟨out,valid,?_⟩
  intro x
  have read := DonorMeters.forestLoad_perm eq x
  rw [show forestLoad (_++_) x=_ from mass_append_exact _ _ _] at read
  change _=forestLoad (row.paid.bill.map (fun e=>(e.host,e.weight))) x+forestLoad (Gd.rows.flatMap (fun r=>pricedHeadRow r.2)) x at read
  rw [R.load] at read
  change _=baseline x+final world.loads row.paid.bill x
  rw [final_bill_sum]
  exact read.trans (by omega)

end HeadCredit
end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
