module
public import BHPT.SmallCoreAssistedLargeAdvance
public import BHPT.SmallCoreExceptionalTipCharge
public import BHPT.SmallCoreAssistedRows
public import BHPT.SmallCoreAssistedDegreeForecast

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.LargeStock
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

/-- Native history of remaining original exceptional jobs with every
date's actual original map and exact cut/core debit. In particular
the terminal incidence ledger is not divorced from its guest maps. -/
inductive Run :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    Z.LargeStock M done jobs → Z.LargeStock (A:=A) (q:=q) (z:=z) M C [] → Type
  | finish (v : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []) : Run v v
  | add {done : List (Fin (m+1+p))} {job : LargeGuest A p K n b q z}
      {rest : List (LargeGuest A p K n b q z)} (v : Z.LargeStock M done (job::rest))
      (pay : JobReceipt Z Q W job v.core) (next : Z.LargeStock M (done++[job.id]) rest)
      (cores : next.core=v.core++pay.core.payment (fun _ => true))
      (arcs : next.cut.arcs=v.cut.arcs++pay.arcs)
      (book : next.booked=v.booked++job.source.weightBill pay.core)
      {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []} (tail : Run next last) :
      Run v last

/-- A chronological assisted run never forgets its original core debit. -/
theorem Run.retains_core {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    {B : Z.LargeStock M done jobs} {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}
    (H : Run Z M B last) : B.core⊆last.core := by
  induction H with
  | finish => exact fun _ h => h
  | add v pay next cores arcs _ tail ih =>
    intro e em
    apply ih
    rw [cores]
    exact List.mem_append_left _ em

theorem run_all {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    (B : Z.LargeStock M done jobs)
    (small : ∀ j∈jobs,(A j.id).coreLabels.length≤b)
    (coreSmall : ∀ j∈jobs,(A j.id).coreGraph.edges.length≤b) :
    ∃ last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [],Nonempty (Run Z M B last) := by
  induction jobs generalizing done with
  | nil =>
    have finish : done=C := by simpa using B.stepCount
    subst done
    exact ⟨B,⟨.finish B⟩⟩
  | cons j rest ih =>
    obtain ⟨pay,next,cores,arcs,weights⟩ := B.advance Z M (small j List.mem_cons_self)
      (coreSmall j List.mem_cons_self)
    obtain ⟨last,⟨history⟩⟩ := ih next
      (fun a mem => small a (List.mem_cons_of_mem _ mem))
      (fun a mem => coreSmall a (List.mem_cons_of_mem _ mem))
    exact ⟨last,⟨.add B pay next cores arcs weights history⟩⟩

/-- Exact physical support of each new chronological payment. The
bigger early stock contains the old (including off-palette) payments;
none of them is accidentally attributed to the assisted guests. -/
theorem run_all_scoped {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    (B : Z.LargeStock M done jobs)
    (small : ∀ j∈jobs,(A j.id).coreLabels.length≤b)
    (coreSmall : ∀ j∈jobs,(A j.id).coreGraph.edges.length≤b) :
    ∃ last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [], Nonempty (Run Z M B last) ∧
      last.ignored=B.ignored ∧
      (∀ e∈last.core,e∈B.core ∨ (onPanel ((Q++C)++W) e ∧ (e.low∈W ∨ e.high∈W))) := by
  induction jobs generalizing done with
  | nil =>
    have finish : done=C := by simpa using B.stepCount
    subst done
    exact ⟨B,⟨.finish B⟩,rfl,fun _ h => .inl h⟩
  | cons j rest ih =>
    obtain ⟨pay,next,cores,arcs,old,scope,touch,weights⟩ := B.advance_scoped Z M
      (small j List.mem_cons_self) (coreSmall j List.mem_cons_self)
    obtain ⟨last,⟨history⟩,skip,placed⟩ := ih next
      (fun a mem => small a (List.mem_cons_of_mem _ mem))
      (fun a mem => coreSmall a (List.mem_cons_of_mem _ mem))
    refine ⟨last,⟨.add B pay next cores arcs weights history⟩,skip.trans old,?_⟩
    intro e em
    rcases placed e em with early|inside
    · rw [cores] at early
      rcases List.mem_append.mp early with early|new
      · exact .inl early
      · have hit := touch e new
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp new
        have ends := PartialEmbedding.mem_ownedSource.mp a.property
        have l := scope _ ends.2.1
        have h := scope _ ends.2.2.1
        exact .inr ⟨(pay.core.transport_ends a).elim
          (fun ⟨e,f⟩ => ⟨e ▸ l,f ▸ h⟩) (fun ⟨e,f⟩ => ⟨f ▸ h,e ▸ l⟩),hit⟩
    · exact .inr inside

/-- One actual original assisted date, retaining the same guard and
outside choices, pre-existing host graph and original paid tips. -/
structure DatedJob (Q W : List (Fin (m+1+p))) where
  job : LargeGuest A p K n b q z
  prior : List (Edge (m+1+p))
  receipt : JobReceipt Z Q W job prior

namespace Run

open DiffuseOwner
variable {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
  {B : Z.LargeStock M done jobs} {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}

noncomputable def tipBill :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    {B : Z.LargeStock M done jobs} → Run Z M B last → List (Fin (m+1+p) × Nat)
  | _,_,_,.finish _ => []
  | _,_,_,.add _ pay _ _ _ _ tail => tipBill tail++tipChargeOn pay.core W

/-- True prospective leaf and incidence bills measured on the same
physical dated embeddings that paid the assisted cuts. -/
noncomputable def donorBook :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    {B : Z.LargeStock M done jobs} → Run Z M B last → DonorMeters (m+1+p)
  | _,_,_,.finish _ => ⟨[],[],[]⟩
  | _,_,_,.add (job:=j) _ pay _ _ _ _ tail => (donorBook tail).append (j.donorBill pay.core W)

noncomputable def degreeBook :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    {B : Z.LargeStock M done jobs} → Run Z M B last → List (Fin (m+1+p)×Nat)
  | _,_,_,.finish _ => []
  | _,_,_,.add (job:=j) _ pay _ _ _ _ tail =>
    (degreeBook tail)++Regular.Layout.SpreadMarch.prepay pay.core W (A j.id).coreGraph.degree

noncomputable def placedCore :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    {B : Z.LargeStock M done jobs} → Run Z M B last → List (Edge (m+1+p))
  | _,_,_,.finish _ => []
  | _,_,_,.add _ pay _ _ _ _ tail => pay.core.payment (fun _ => true)++placedCore tail

def spentArcs :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    {B : Z.LargeStock M done jobs} → Run Z M B last → DirectedSystem (m+1+p)
  | _,_,_,.finish _ => []
  | _,_,_,.add _ pay _ _ _ _ tail => pay.arcs++spentArcs tail

theorem core_split (trace : Run Z M B last) : last.core=B.core++trace.placedCore := by
  induction trace with
  | finish => simp [placedCore]
  | add prior pay next core arcs _ rest ih =>
    rw [ih,core]
    simp only [placedCore,List.append_assoc]

theorem arcs_split (trace : Run Z M B last) : last.cut.arcs=B.cut.arcs++trace.spentArcs := by
  induction trace with
  | finish => simp [spentArcs]
  | add prior pay next core arcs _ rest ih =>
    rw [ih,arcs]
    simp only [spentArcs,List.append_assoc]

def dates :
    {done : List (Fin (m+1+p))} → {jobs : List (LargeGuest A p K n b q z)} →
    {B : Z.LargeStock M done jobs} → Run Z M B last → List (DatedJob (A:=A) (p:=p) (q:=q) (z:=z) (b:=b) (K:=K) Z Q W)
  | _,_,_,.finish _ => []
  | _,_,_,.add (job:=job) prior pay _ _ _ _ tail => ⟨job,prior.core,pay⟩::dates tail

theorem names (trace : Run Z M B last) : trace.dates.map (fun a => a.job.id)=jobs.map LargeGuest.id := by
  induction trace with
  | finish => rfl
  | add prior pay next core arcs _ rest ih => simp only [dates,List.map_cons,ih]

theorem date_cores (trace : Run Z M B last) :
    trace.dates.flatMap (fun a => a.receipt.core.payment (fun _ => true)) = trace.placedCore := by
  induction trace with
  | finish => rfl
  | add prior pay next core arcs _ rest ih => simp only [dates,List.flatMap_cons,placedCore,ih]

theorem date_arcs (trace : Run Z M B last) :
    trace.dates.flatMap (fun a => a.receipt.arcs) = trace.spentArcs := by
  induction trace with
  | finish => rfl
  | add prior pay next core arcs _ rest ih => simp only [dates,List.flatMap_cons,spentArcs,ih]

theorem date_tips (trace : Run Z M B last) :
    (trace.dates.flatMap (fun a => tipChargeOn a.receipt.core W)).Perm trace.tipBill := by
  induction trace with
  | finish => exact .nil
  | add prior pay next core arcs _ rest ih =>
    simp only [dates,List.flatMap_cons,tipBill]
    exact (ih.append_left _).trans List.perm_append_comm

end Run

/-- Bounded actual costs at one prefix; the next mask is compiled
from these exact invoices and the same native debit. -/
def assistedBan (B : DonorMeters w) (z : Nat) : List (Fin w) :=
  busyForest B.incidences (z/250000) ++ busyForest B.selectedChildren (400000*z)

structure AssistedDebt (B : DonorMeters w) (z p d : Nat) : Prop where
  incCap : ∀ y,forestLoad B.incidences y≤z/250000+z/10000000000
  selCap : ∀ y,forestLoad B.selectedChildren y≤400000*z+10009*z
  inc : 10000000000*mass B.incidences Prod.snd≤z*d
  selected : mass B.selectedChildren Prod.snd≤10009*z*d
  spread : mass B.spreadChildren Prod.snd=0

theorem AssistedDebt.empty (z p : Nat) : AssistedDebt (⟨[],[],[]⟩ : DonorMeters w) z p 0 :=
  ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,
    by simp [mass],by simp [mass],rfl⟩

theorem AssistedDebt.mask {d : Nat} {B : DonorMeters w} (h : AssistedDebt B z p d)
    (big : 1000000≤z) (done : d≤z) : (assistedBan B z).length≤z/5 := by
  let i := (busyForest B.incidences (z/250000)).length
  let s := (busyForest B.selectedChildren (400000*z)).length
  have i0 : z≤500000*(z/250000) := by omega
  have a := Nat.le_trans (Nat.mul_le_mul_left 10000000000 (busyForest_count B.incidences (z/250000)))
    (Nat.le_trans h.inc (Nat.mul_le_mul_left _ done))
  have ic : 20000*i≤z := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0<z)).mp
    apply (Nat.mul_le_mul_left_iff (by decide : 0<500000)).mp
    calc
      500000*(z*(20000*i)) = 10000000000*(z*i) := by
        rw [←Nat.mul_assoc z 20000 i,←Nat.mul_assoc,Nat.mul_left_comm 500000 z 20000]
        rw [show (500000:Nat)*20000=10000000000 by decide]
        ac_rfl
      _ ≤ 10000000000*((500000*(z/250000))*i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ i0)
      _ = 500000*(10000000000*(z/250000*i)) := by ac_rfl
      _ ≤ 500000*(z*z) := Nat.mul_le_mul_left _ a
  have sc : 400000*s≤10009*z := by
    have a := Nat.le_trans (busyForest_count B.selectedChildren (400000*z))
      (Nat.le_trans h.selected (Nat.mul_le_mul_left _ done))
    apply (Nat.mul_le_mul_left_iff (by omega : 0<z)).mp
    change (400000*z)*s≤(10009*z)*z at a
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using a
  rw [assistedBan,List.length_append]
  change i+s≤z/5
  omega

theorem AssistedDebt.push {d : Nat} {B : DonorMeters w} (h : AssistedDebt B z p d)
    {A' : Fin w→Tree}
    (j : LargeGuest A' p K n b q z) {H : Graph w}
    (f : PartialEmbedding (A' j.id).graph H (finalLive j.source.fixed j.source.steps))
    (W : List (Fin w)) (Kbig : 10^20≤K) (qsmall : q≤9*z) (psmall : p≤8*z)
    (npos : 0<n) (tiny : 10^20*b≤n)
    (avoid : ∀ u∈finalLive j.source.fixed j.source.steps,f.image u∈W→f.image u∉assistedBan B z) :
    AssistedDebt ((j.donorBill f W).append B) z p (d+1) := by
  obtain ⟨i,s,a⟩ := j.donor_bill_totals f W Kbig qsmall psmall npos tiny
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply DonorMeters.prepay_caps f W j.source.prefix_live_distinct _ _ _ _ h.incCap
    · intro u _ _
      exact Nat.le_trans (DonorMeters.incidenceCost_le _ _) (j.donor_list_bounds Kbig qsmall psmall npos tiny).1
    · exact fun u um uw off => avoid u um uw (List.mem_append_left _ off)
  · apply DonorMeters.prepay_caps f W j.source.prefix_live_distinct _ _ _ _ h.selCap
    · intro u _ _
      have x := Regular.Layout.SpreadMarch.fee_sum (live:=[u]) j.source.main.root j.source.selected
        (by simp) j.selected_nd
      change Regular.Layout.SpreadMarch.childFee (A' j.id) j.source.main.root j.source.selected u+0≤_ at x
      have wt := j.source.selectedWeight.2
      omega
    · exact fun u um uw off => avoid u um uw (List.mem_append_right _ off)
  · simp only [DonorMeters.append,mass_append_exact,Nat.mul_add,Nat.mul_one]
    have t := h.inc; omega
  · simp only [DonorMeters.append,mass_append_exact,Nat.mul_add,Nat.mul_one]
    have t := h.selected; omega
  · simp [DonorMeters.append,mass_append_exact,a,h.spread]

private theorem donor_append_assoc (A B C : DonorMeters w) :
    (A.append B).append C=A.append (B.append C) := by
  cases A;cases B;cases C;simp [DonorMeters.append,List.append_assoc]

structure OutsideRates (z n b p K q : Nat) (C W : List (Fin u)) : Type where
  time : C.length≤z
  size : 10^12≤z
  donor : z≤W.length
  budget : 10^20*b≤n
  panel : p≤8*z
  stock : 10^20≤K
  quote : q≤9*z
  bank : 1000*b≤W.length

theorem run_all_tip_outer_scoped {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    (B : Z.LargeStock M done jobs) (bill : List (Fin (m+1+p)×Nat))
    (outside : Option (OutsideRates z n b p K q C W))
    (debt : DonorMeters (m+1+p))
    (forecast : List (Fin (m+1+p)×Nat))
    (firstForecast : ∀ O,outside=.some O → DegreeForecast forecast W.length b done.length)
    (firstDebt : ∀ O,outside=.some O → AssistedDebt debt z p done.length)
    (firstOut : ∀ O,outside=.some O →
      n*mass B.core (qCost C)≤100*b*p*done.length ∧
      ∀ x∈W,(targetsInto B.core C x).length≤z/10000000000+1)
    (threshold bump maxSize allowance : Nat) (positive : 0<threshold)
    (budget : mass bill Prod.snd+jobs.length*maxSize≤threshold*allowance)
    (before : ∀ x,forestLoad bill x≤threshold+bump)
    (room : 1+p/1000+M.donorCap+b+3+max (M.donorThreshold+b) M.panelCap+
      3*(max M.panelCap M.startCW)+allowance+(if outside.isSome then W.length/100+z/5+W.length/20 else 0)≤W.length)
    (small : ∀ j∈jobs,(A j.id).coreLabels.length≤b)
    (coreSmall : ∀ j∈jobs,(A j.id).coreGraph.edges.length≤b)
    (large : ∀ j∈jobs,2≤(A j.id).size)
    (weight : ∀ j∈jobs,(A j.id).size≤maxSize)
    (localMax : ∀ j∈jobs,∀ u,DiffuseOwner.tipCount (A j.id) u≤bump) :
    ∃ last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [],∃ S : Run Z M B last,
      last.ignored=B.ignored ∧
      (∀ e∈last.core,e∈B.core ∨ (onPanel ((Q++C)++W) e ∧ (e.low∈W ∨ e.high∈W))) ∧
      (∀ y,forestLoad (S.tipBill++bill) y≤threshold+bump) ∧
      mass (S.tipBill++bill) Prod.snd≤mass bill Prod.snd+jobs.length*maxSize ∧
      (∀ O,outside=.some O → n*mass last.core (qCost C)≤100*b*p*C.length ∧
        ∀ x∈W,(targetsInto last.core C x).length≤z/10000000000+1) ∧
      (∀ O,outside=.some O → AssistedDebt (S.donorBook.append debt) z p C.length) ∧
      (∀ O,outside=.some O → DegreeForecast (S.degreeBook++forecast) W.length b C.length) := by
  induction jobs generalizing done bill debt forecast with
  | nil =>
    have finish : done=C := by simpa using B.stepCount
    subst done
    refine ⟨B,.finish B,rfl,fun _ h => .inl h,before,by simp [Run.tipBill],firstOut,?_,?_⟩
    · intro O eq
      cases debt
      simpa [Run.donorBook,DonorMeters.append] using firstDebt O eq
    · intro O eq
      simpa only [Run.degreeBook,List.nil_append] using firstForecast O eq
  | cons j rest ih =>
    let X := busyForest bill threshold
    have slots : X.length≤allowance := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (busyForest_count bill threshold) (Nat.le_trans (Nat.le_add_right _ _) budget)) positive
    let Y := if outside.isSome then busyForest (incidenceRows B.core C) (z/10000000000) else []
    have extraCount : Y.length≤(if outside.isSome then W.length/100 else 0) := by
      cases outside with
      | none => simp [Y]
      | some O =>
        change (busyForest (incidenceRows B.core C) (z/10000000000)).length≤W.length/100
        have h := congrArg List.length B.stepCount
        have d : done.length≤C.length := by simp only [List.length_append] at h;omega
        exact assisted_C_busy_size B.core C W M.pos O.budget O.size O.donor
          (Nat.le_trans d O.time) O.panel (firstOut O rfl).1
    let D := if outside.isSome then assistedBan debt z else []
    have debtCount : D.length≤(if outside.isSome then z/5 else 0) := by
      cases outside with
      | none => simp [D]
      | some O =>
        change (assistedBan debt z).length≤z/5
        have h := congrArg List.length B.stepCount
        have d : done.length≤C.length := by simp only [List.length_append] at h;omega
        exact (firstDebt O rfl).mask (by have u := O.size;omega) (Nat.le_trans d O.time)
    let Fw := if outside.isSome then busyForest forecast (W.length/12) else []
    have fCount : Fw.length≤(if outside.isSome then W.length/20 else 0) := by
      cases outside with
      | none => simp [Fw]
      | some O =>
        change (busyForest forecast (W.length/12)).length≤W.length/20
        have h := congrArg List.length B.stepCount
        have d : done.length≤C.length := by simp only [List.length_append] at h;omega
        have b : 24≤W.length := by have x := O.size;have y := O.donor;omega
        exact (firstForecast O rfl).mask (Nat.le_trans d (Nat.le_trans O.time O.donor)) O.bank b
    have extra : 1+p/1000+M.donorCap+b+3+max (M.donorThreshold+b) M.panelCap+
        3*(max M.panelCap M.startCW)+(X++(Y++(D++Fw))).length≤W.length := by
      simp only [List.length_append]
      cases outside <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ite_false, ite_true] at extraCount debtCount fCount room <;> omega
    obtain ⟨pay,next,cores,arcs,old,scope,touch,avoids,addedOut,changed,booked⟩ :=
      B.advance_outer_masked Z M (X++(Y++(D++Fw))) extra
        (small j List.mem_cons_self) (coreSmall j List.mem_cons_self)
    have nextOut (O) (on : outside=.some O) :
        n*mass next.core (qCost C)≤100*b*p*(done++[j.id]).length ∧
        ∀ x∈W,(targetsInto next.core C x).length≤z/10000000000+1 := by
      obtain ⟨past,atC⟩ := firstOut O on
      constructor
      · rw [cores,mass_append_exact,Nat.mul_add,List.length_append,List.length_singleton,
          Nat.mul_add,Nat.mul_one]
        exact Nat.add_le_add past addedOut
      · apply changed _ atC
        intro y hy
        exact List.mem_append_right _ (List.mem_append_left _
          (by simpa only [Y,on,Option.isSome_some,ite_true] using hy))
    let added := tipChargeOn pay.core W
    have rate := Nat.le_trans (tipChargeOn_mass pay.core W (large j List.mem_cons_self))
      (weight j List.mem_cons_self)
    have stock : mass (added++bill) Prod.snd+rest.length*maxSize≤threshold*allowance := by
      rw [mass_append_exact]
      change mass added Prod.snd≤maxSize at rate
      rw [List.length_cons,Nat.add_mul,Nat.one_mul] at budget
      omega
    have load := tipChargeOn_advance pay.core W bill threshold bump before
      (fun u _ _ _ => localMax j List.mem_cons_self u) (fun u _ h w bad => avoids u h w (List.mem_append_left _ bad))
    let newDebt := (j.donorBill pay.core W).append debt
    have nextDebt (O) (on : outside=.some O) : AssistedDebt newDebt z p (done++[j.id]).length := by
      rw [List.length_append,List.length_singleton]
      exact (firstDebt O on).push j pay.core W O.stock O.quote O.panel M.pos O.budget
        (fun u um uw seen => avoids u um uw (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
          (by simpa only [D,on,Option.isSome_some,ite_true] using seen)))))
    let newForecast := Regular.Layout.SpreadMarch.prepay pay.core W (A j.id).coreGraph.degree++forecast
    have nextForecast (O) (on : outside=.some O) : DegreeForecast newForecast W.length b (done++[j.id]).length := by
      rw [List.length_append,List.length_singleton]
      exact (firstForecast O on).push W pay.core j.source.prefix_live_distinct
        (fun u h => j.source.prefix_live_core u h) (coreSmall j List.mem_cons_self)
        (fun u um uw seen => avoids u um uw (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (by simpa only [Fw,on,Option.isSome_some,ite_true] using seen)))))
    obtain ⟨last,history,skip,placed,weights,used,endOut,finalDebt,fullForecast⟩ :=
      ih next (added++bill) newDebt newForecast nextForecast nextDebt nextOut stock load
      (fun a s => small a (List.mem_cons_of_mem _ s))
      (fun a s => coreSmall a (List.mem_cons_of_mem _ s))
      (fun a s => large a (List.mem_cons_of_mem _ s))
      (fun a s => weight a (List.mem_cons_of_mem _ s))
      (fun a s => localMax a (List.mem_cons_of_mem _ s))
    refine ⟨last,.add B pay next cores arcs booked history,skip.trans old,?_ ,?_ ,?_,endOut,?_,?_⟩
    · intro e em
      rcases placed e em with early|inside
      · rw [cores] at early
        rcases List.mem_append.mp early with early|new
        · exact .inl early
        · have hit := touch e new
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp new
          have ends := PartialEmbedding.mem_ownedSource.mp a.property
          have l := scope _ ends.2.1
          have h := scope _ ends.2.2.1
          exact .inr ⟨(pay.core.transport_ends a).elim
            (fun ⟨e,f⟩ => ⟨e ▸ l,f ▸ h⟩) (fun ⟨e,f⟩ => ⟨f ▸ h,e ▸ l⟩),hit⟩
      · exact .inr inside
    · simpa only [Run.tipBill,List.append_assoc] using weights
    · change mass ((history.tipBill++added)++bill) Prod.snd≤_
      rw [List.append_assoc]
      apply Nat.le_trans used
      rw [mass_append_exact,List.length_cons,Nat.add_mul,Nat.one_mul]
      change mass added Prod.snd≤maxSize at rate
      omega
    · intro O on
      change AssistedDebt ((history.donorBook.append (j.donorBill pay.core W)).append debt) z p C.length
      rw [donor_append_assoc]
      exact finalDebt O on
    · intro O on
      simpa only [Run.degreeBook,List.append_assoc] using fullForecast O on

theorem run_all_tip_scoped {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    (B : Z.LargeStock M done jobs) (bill : List (Fin (m+1+p)×Nat))
    (threshold bump maxSize allowance : Nat) (positive : 0<threshold)
    (budget : mass bill Prod.snd+jobs.length*maxSize≤threshold*allowance)
    (before : ∀ x,forestLoad bill x≤threshold+bump)
    (room : 1+p/1000+M.donorCap+b+3+max (M.donorThreshold+b) M.panelCap+
      3*(max M.panelCap M.startCW)+allowance≤W.length)
    (small : ∀ j∈jobs,(A j.id).coreLabels.length≤b)
    (coreSmall : ∀ j∈jobs,(A j.id).coreGraph.edges.length≤b)
    (large : ∀ j∈jobs,2≤(A j.id).size)
    (weight : ∀ j∈jobs,(A j.id).size≤maxSize)
    (localMax : ∀ j∈jobs,∀ u,DiffuseOwner.tipCount (A j.id) u≤bump) :
    ∃ last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [],∃ S : Run Z M B last,
      last.ignored=B.ignored ∧
      (∀ e∈last.core,e∈B.core ∨ (onPanel ((Q++C)++W) e ∧ (e.low∈W ∨ e.high∈W))) ∧
      (∀ y,forestLoad (S.tipBill++bill) y≤threshold+bump) ∧
      mass (S.tipBill++bill) Prod.snd≤mass bill Prod.snd+jobs.length*maxSize := by
  obtain ⟨last,S,skip,placed,loads,used,_,_,_⟩ := run_all_tip_outer_scoped Z M B bill none ⟨[],[],[]⟩ []
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (fun _ h => by cases h) threshold bump maxSize allowance positive budget before
    (by simpa only [Option.isSome_none,Bool.false_eq_true,ite_false,Nat.add_zero] using room)
    small coreSmall large weight localMax
  exact ⟨last,S,skip,placed,loads,used⟩

theorem foreign_fresh {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    (B : Z.LargeStock M done jobs)
    (last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [])
    (skip : last.ignored=B.ignored)
    (placed : ∀ e∈last.core,e∈B.core ∨ (onPanel ((Q++C)++W) e ∧ (e.low∈W ∨ e.high∈W)))
    {e : Edge (m+1+p)} (fresh : e∈(debitForest Z.hostGraph (Z.internalDebits++B.prev)).edges)
    (coreOff : ¬(onPanel ((Q++C)++W) e ∧ (e.low∈W ∨ e.high∈W)))
    (cutOff : e∉(cutZone Q C).edges) :
    e∈(debitForest Z.hostGraph (Z.internalDebits++last.prev)).edges := by
  have before := mem_debitForest.mp fresh
  refine mem_debitForest.mpr ⟨before.1,fun after => ?_⟩
  have name := last.named.mem_iff.mp after
  rcases List.mem_append.mp name with eOld|eNew
  · rw [skip] at eOld
    exact before.2 (B.named.mem_iff.mpr (List.mem_append_left _ eOld))
  · rcases List.mem_append.mp eNew with eCore|eCut
    · exact (placed e eCore).elim
        (fun h => before.2 (B.named.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ h))))
        coreOff
    · exact cutOff (last.cut.physical.physical eCut)

theorem residual_degree (B : Z.LargeStock (A:=A) (q:=q) (z:=z) M C [])
    (both : (Q++C).Nodup) : ∀ x,B.cut.physical.residual.degree x<p := by
  have qpos : 0<Q.length := by rw [M.qLen]; have h := M.big; omega
  intro x
  simpa only [M.qLen] using B.cut.row_stock_closed rfl both qpos x

end BHPT.SmallCore.Regular.Layout.LargeStock
