module
public import BHPT.SmallCoreExceptionalHeavyCompletedRows
public import BHPT.SmallCoreSelectedPaidFamily
public import BHPT.SmallCoreSelectedFirstWorld
public import BHPT.SmallCoreSpreadPassive

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy Regular.Layout.SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "V" => (P.family Z A)
local notation "T" => (fun i : Fin K=>Z.exceptionalFamily (A.U.get i))
local notation "C" => (SelectedInputFamily.cells Z A)

noncomputable def heavyAmbient : List (Edge N) :=
  A.peelPaid++(List.finRange K).flatMap (fun i=>((V).row i).earlier.bill)

theorem ambient_partition : P.after.Perm ((P.heavyAmbient Z A)++
    (List.finRange K).flatMap (fun i=>((V).row i).core.payment (fun _=>true))) := by
  let L := (List.finRange K).map (fun i=>((V).row i).primitive)
  have e := primitive_interleave L
  have swap : (L.flatMap PrimitiveBill.all).Perm ((L.flatMap PrimitiveBill.leaves)++L.flatMap PrimitiveBill.core) :=
    e.symm.trans List.perm_append_comm
  apply (P.family_invoice Z A).trans
  simpa only [L,List.flatMap_map,Function.comp_def,NativeSelectedInput.primitive,PrimitiveBill.fromDate,heavyAmbient,List.append_assoc] using swap.append_left A.peelPaid

theorem ambient_reverse {U : List (Fin N)} (x : Fin N) :
    (targetsInto (Z.internalDebits++P.heavyAmbient Z A) U x).length≤
      (targetsInto (Z.internalDebits++P.after) U x).length := by
  have eq := (targets_into_perm ((P.ambient_partition Z A).append_left Z.internalDebits) U x).length_eq
  rw [eq,←List.append_assoc]
  conv => rhs; rw [target_into_append,List.length_append]
  exact Nat.le_add_right _ _

variable (kind : ∀ i : Fin A.U.length,Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
local notation "H" => (SelectedInputFamily.roster Z A V kind)
local notation "JobAt" => (HeavyDateRoster.jobs Z H C)

theorem oldQ (i : Fin K) :
    ∀ u∈(JobAt i).old,(JobAt i).seed.image u∈A.U→u∈(JobAt i).originalAux :=
  HeavyDateRoster.dated_only_aux Z H («C»:=C) i ((V).donorAncestors i)
    (fun x xw xu=> (List.nodup_append.mp Z.exception_separate).2.2 x
      (List.mem_append_left _ (A.peel.remain xu)) x xw rfl)

noncomputable def beginningRows :
    List (HeavyDateRoster.CreditTag K N A.U) :=
  (List.finRange K).map (fun i=>
    (i,HeavyDatedJob.Receipt.creditBefore Z (J:=JobAt i) (P.oldQ Z A kind i)))

theorem reseed_names (i : Fin K) : (JobAt i).old.Perm ((V).row i).old := by
  change (((V).row i).date.done.map Prod.fst++((V).row i).date.aux).Perm _
  rw [((V).row i).date.done_names]
  exact ((V).row i).date.oldNames

theorem initial_rows_paid :
    P.after.Perm (P.heavyAmbient Z A++(P.beginningRows Z A kind).flatMap (fun r=>r.2.debit)) := by
  have localProof (i : Fin K) :
      ((V).row i).core.payment (fun _=>true) |>.Perm
        ((HeavyDatedJob.Receipt.creditBefore Z (J:=JobAt i) (P.oldQ Z A kind i)).debit) :=
    PartialEmbedding.payment_reindexed ((V).row i).core (JobAt i).seed
      (fun _=>(P.reseed_names Z A kind i).mem_iff.symm) (fun _ _=>rfl) (fun _=>true)
  apply (P.ambient_partition Z A).trans
  apply List.Perm.append_left
  unfold beginningRows
  rw [List.flatMap_map]
  generalize hr : List.finRange K=L
  clear hr
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (localProof i).append ih

noncomputable def initialHeadQuote (x : Fin N) :=
  forestLoad ((P.beginningRows Z A kind).flatMap (fun r=>HeavyDateRoster.pricedHeadRow r.2)) x

noncomputable def initialPassiveQuote :=
  HeavyDateRoster.NativeGuard.passiveBill A.U W (P.beginningRows Z A kind)

noncomputable def initialDegreeQuote :=
  (P.beginningRows Z A kind).flatMap (fun r=>prepay r.2.map W r.2.tree.coreGraph.degree)

noncomputable def initialTipQuote :=
  (P.beginningRows Z A kind).flatMap (fun r=>prepay r.2.map W (tipCount r.2.tree))

noncomputable def initialIncidenceQuote :=
  (P.beginningRows Z A kind).flatMap (fun r=>r.2.charges W)

noncomputable def initialRootedQuote (I : List (Fin K)) :=
  HeavyDateRoster.TracedRun.originalRootedPrefix Z H C W I

theorem initial_keys_nodup :
    ((P.beginningRows Z A kind).map Prod.fst).Nodup := by
  simp [beginningRows,List.map_map,Function.comp_def,List.nodup_finRange]

theorem heavy_light_nodup : (((V).heavyIds Z A)++((V).lightIds Z A)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange _).filter _,(List.nodup_finRange _).filter _,?_⟩
  intro i hi j hj eq
  subst j
  have h := (List.mem_filter.mp hi).2
  simpa [h] using (List.mem_filter.mp hj).2

noncomputable def mount_guard (meter : DonorMeters N)
    (actual : meter.incidences.Perm (P.initialIncidenceQuote Z A kind))
    (tariff : HeavyDateRoster.GuardTariffs)
    (qualified : ∀ i u,u∈((V).row i).date.selected++((V).row i).date.aux→
      10^200*(T i).coreGraph.degree u≤tipCount (T i) u)
    (degree : ∀ y,forestLoad (P.initialDegreeQuote Z A kind) y≤tariff.degreeStop+tariff.degreeBump)
    (tips : ∀ y,forestLoad (P.initialTipQuote Z A kind) y≤tariff.tipStop+tariff.tipBump) :
    HeavyDateRoster.NativeGuard Z H («C»:=C) («W»:=W) (P.oldQ Z A kind) (P.heavyAmbient Z A) tariff
      (P.initialHeadQuote Z A kind) (10^200) [] [] (((V).heavyIds Z A)++((V).lightIds Z A))
      ((V).firstWorld Z A P.trace meter) := by
  let Gd : HeavyDateRoster.PhysicalGuard Z H C A.U W (P.oldQ Z A kind) (P.heavyAmbient Z A) (((V).heavyIds Z A)++((V).lightIds Z A)) ((V).firstWorld Z A P.trace meter) :=
    ⟨P.beginningRows Z A kind,P.initial_keys_nodup Z A kind,
      fun i _=>List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,P.initial_rows_paid Z A kind,actual⟩
  refine ⟨Gd,⟨?_,?_⟩,P.initialDegreeQuote Z A kind,P.initialTipQuote Z A kind,.refl _,.refl _,degree,tips⟩
  · intro r hr u um
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact qualified i u (by
      rcases List.mem_append.mp um with s|a
      · exact List.mem_append_left _ (((V).row i).date.sampled_todo.mem_iff.mp s)
      · exact List.mem_append_right _ a)
  · intro x; change _=_+0; simp only [Nat.add_zero]; rfl

theorem quote_slope (sc : Scale n Paper.R Paper.δ) :
    ∀ i u,u∈((V).row i).date.selected++((V).row i).date.aux→
      10^200*(T i).coreGraph.degree u≤tipCount (T i) u := by
  intro i u hu
  exact Z.prospective_slope sc ((A.M.original (A.U.get i) (List.get_mem _ i)).bounds u
    (((V).row i).source hu)).2.2

theorem quote_auxiliary_price (i : Fin K) (Qs : List (Fin N)) (off : ∀ x∈W,x∉Qs)
    (price : Fin (T i).order→Nat) :
    prepay (JobAt i).seed Qs price=
      (((V).row i).date.aux.map (fun u=>(((V).row i).core.image u,price u))).filter (fun r=>decide (r.1∈Qs)) := by
  let Rw := (V).row i
  unfold prepay
  change ((((Rw.date.done.map Prod.fst++Rw.date.aux).filter
      (fun u=>decide (Rw.core.image u∈Qs))).map (fun u=>(Rw.core.image u,price u))))=_
  rw [Rw.date.done_names,List.filter_append]
  have no : (Rw.date.donors.filter (fun u=>decide (Rw.core.image u∈Qs)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hm
    intro h
    exact off _ ((V).donorAncestors i u hm) (of_decide_eq_true h)
  rw [no,List.nil_append]
  change ((Rw.date.aux.filter _).map _)=((Rw.date.aux.map _).filter _)
  rw [List.filter_map]
  rfl

theorem quote_auxiliary (i : Fin K) (Qs : List (Fin N)) (off : ∀ x∈W,x∉Qs) :
    prepay (JobAt i).seed Qs (tipCount (T i))=
      (((V).row i).primitive.auxiliary.filter (fun r=>decide (r.1∈Qs))) := by
  exact P.quote_auxiliary_price Z A kind i Qs off (tipCount (T i))

theorem quote_donors (i : Fin K) (price : Fin (T i).order→Nat) :
    prepay (JobAt i).seed W price=
      (((V).row i).date.donors.map (fun u=>(((V).row i).core.image u,price u))) := by
  let Rw := (V).row i
  unfold prepay
  change ((((Rw.date.done.map Prod.fst++Rw.date.aux).filter
      (fun u=>decide (Rw.core.image u∈W))).map (fun u=>(Rw.core.image u,price u))))=_
  rw [Rw.date.done_names,List.filter_append]
  have no : (Rw.date.aux.filter (fun u=>decide (Rw.core.image u∈W)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hm
    have panel := P.aux_on_panel Z A i u hm
    have r : Rw.core.image u∈Z.exceptionActive++Z.exceptionPassive := by
      exact (List.mem_append.mp panel).elim (fun x=>List.mem_append_left _ (A.peel.remain x)) (List.mem_append_right _)
    have nd := (List.nodup_append.mp Z.exception_separate).2.2
    have apart : Rw.core.image u∉W := fun x=>nd _ r _ x rfl
    simp [apart]
  rw [no,List.append_nil,List.filter_eq_self.mpr (fun u h=>decide_eq_true ((V).donorAncestors i u h))]

theorem head_quote_bound (x : Fin N) :
    P.initialHeadQuote Z A kind x≤10^33*K := by
  let I := List.finRange K
  let all := I.flatMap (fun i=>((V).row i).primitive.auxiliary)
  have raw := ((P.primitive_order Z A).flatMap_right (fun r=>r.2.auxiliary))
  rw [List.flatMap_map] at raw
  have budget : forestLoad all x≤10^33*K :=
    Nat.le_trans (Nat.le_of_eq (DonorMeters.forestLoad_perm raw x)) (P.price x)
  have off : ∀ x∈W,x∉A.U := fun x xw xx=> (List.nodup_append.mp Z.exception_separate).2.2 _ (List.mem_append_left _ (A.peel.remain xx)) _ xw rfl
  have quot : (P.initialHeadQuote Z A kind x)≤forestLoad all x := by
    unfold initialHeadQuote beginningRows
    rw [List.flatMap_map]
    unfold forestLoad
    rw [mass_flat,mass_flat]
    apply DegreeLedger.sum_map_le
    intro i _
    change mass (prepay (JobAt i).seed A.U (tipCount (T i))) _≤_
    rw [P.quote_auxiliary Z A kind i A.U off]
    exact Nat.le_trans (Nat.le_of_eq (DegreeLedger.sum_filter_as_weight _ _ _))
      (DegreeLedger.sum_map_le _ _ _ (fun r _=>by split <;> omega))
  exact Nat.le_trans quot budget

theorem passive_quote_bound (sc : Scale n Paper.R Paper.δ) (x : Fin N) :
    forestLoad (P.initialPassiveQuote Z A kind) x≤K/10^40 := by
  let ex := HeavyDateRoster.NativeGuard.passiveLabels A.U W
  have off : ∀ x∈W,x∉ex := fun x h h' => (of_decide_eq_true (List.mem_filter.mp h').2).2 h
  have scale (i : Fin K) (u : Fin (T i).order) (um : u∈((V).row i).date.aux) :
      10^200*(T i).coreGraph.degree u≤tipCount (T i) u :=
    P.quote_slope Z A sc i u (List.mem_append_right _ um)
  let I := List.finRange K
  let all := I.flatMap (fun i=>((V).row i).primitive.auxiliary)
  have raw := ((P.primitive_order Z A).flatMap_right (fun r=>r.2.auxiliary))
  rw [List.flatMap_map] at raw
  have budget : forestLoad all x≤10^33*K :=
    Nat.le_trans (Nat.le_of_eq (DonorMeters.forestLoad_perm raw x)) (P.price x)
  have sum_scaled {α : Type} (L : List α) (f : α→Nat) :
      10^200*mass L f=mass L (fun a=>10^200*f a) := by
    induction L with
    | nil => simp [mass]
    | cons a L ih =>
      change 10^200*(f a+mass L f)=10^200*f a+mass L _
      rw [Nat.mul_add,ih]
  have quot : 10^200*forestLoad (P.initialPassiveQuote Z A kind) x≤forestLoad all x := by
    unfold initialPassiveQuote HeavyDateRoster.NativeGuard.passiveBill beginningRows
    rw [List.flatMap_map]
    unfold forestLoad
    rw [mass_flat,mass_flat,sum_scaled]
    apply DegreeLedger.sum_map_le
    intro i _
    change 10^200*mass (prepay (JobAt i).seed ex (T i).coreGraph.degree) _≤_
    rw [P.quote_auxiliary_price Z A kind i ex off]
    let L := ((V).row i).date.aux.map (fun u=>(((V).row i).core.image u,(T i).coreGraph.degree u))
    have filt : mass (L.filter (fun r=>decide (r.1∈ex))) (fun r=>if r.1=x then r.2 else 0)=
      mass L (fun r=>if r.1∈ex then (if r.1=x then r.2 else 0) else 0) := by
      simpa only [mass,decide_eq_true_eq] using DegreeLedger.sum_filter_as_weight L
        (fun r=>decide (r.1∈ex)) (fun r=>if r.1=x then r.2 else 0)
    change 10^200*mass (L.filter _) _≤_
    rw [filt]
    change _≤mass (((V).row i).date.aux.map _) _
    simp only [L,mass,List.map_map,Function.comp_def]
    change 10^200*mass ((V).row i).date.aux
      (fun u=>if ((V).row i).core.image u∈ex then (if ((V).row i).core.image u=x then (T i).coreGraph.degree u else 0) else 0)
      ≤mass ((V).row i).date.aux (fun u=>if ((V).row i).core.image u=x then tipCount (T i) u else 0)
    rw [sum_scaled]
    apply DegreeLedger.sum_map_le
    intro u um
    by_cases h : ((V).row i).core.image u=x
    · by_cases inEx : ((V).row i).core.image u∈ex
      · simpa only [ite_eq_left h,ite_eq_left inEx,ite_true] using scale i u um
      · simp only [ite_eq_right inEx,Nat.mul_zero,Nat.zero_le]
    · by_cases inEx : ((V).row i).core.image u∈ex
      · simp only [ite_eq_left inEx,ite_eq_right h,Nat.mul_zero,Nat.le_refl]
      · simp only [ite_eq_right inEx,ite_eq_right h,Nat.mul_zero,Nat.le_refl]
  have bound := Nat.le_trans quot budget
  apply (Nat.le_div_iff_mul_le (by decide +kernel)).mpr
  rw [Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_left (c:=10^33) _ (by decide +kernel)
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide +kernel : 10^73≤10^200)) bound

theorem initial_degree_exact :
    (P.initialDegreeQuote Z A kind).Perm (P.ledger.flatMap (fun r=>r.2.coreDegrees)) := by
  have a := (P.primitive_order Z A).flatMap_right (fun r=>r.2.coreDegrees)
  rw [List.flatMap_map] at a
  apply List.Perm.trans _ a
  apply List.Perm.of_eq
  unfold initialDegreeQuote beginningRows
  rw [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  exact P.quote_donors Z A kind i (T i).coreGraph.degree

theorem initial_tips_exact :
    (P.initialTipQuote Z A kind).Perm (P.ledger.flatMap (fun r=>r.2.donor)) := by
  have a := (P.primitive_order Z A).flatMap_right (fun r=>r.2.donor)
  rw [List.flatMap_map] at a
  apply List.Perm.trans _ a
  apply List.Perm.of_eq
  unfold initialTipQuote beginningRows
  rw [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  exact P.quote_donors Z A kind i (tipCount (T i))

theorem initial_incidence_exact :
    (P.initialIncidenceQuote Z A kind).Perm (P.ledger.flatMap (fun r=>r.2.incidences)) := by
  have a := (P.primitive_order Z A).flatMap_right (fun r=>r.2.incidences)
  rw [List.flatMap_map] at a
  apply List.Perm.trans _ a
  apply List.Perm.of_eq
  unfold initialIncidenceQuote beginningRows
  rw [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  change prepay (JobAt i).seed W (DonorMeters.incidenceCost (T i) ((JobAt i).originalSelected++(JobAt i).originalAux))=_
  rw [P.quote_donors Z A kind i]
  apply List.map_congr_left
  intro u _
  apply congrArg (fun y=>(_,y))
  exact ((((V).row i).date.sampled_todo.append_right ((V).row i).date.aux).filter _).length_eq

theorem rooted_quote_row (i : Fin K) :
    prepay (JobAt i).seed W (childFee (T i) (JobAt i).root (JobAt i).originalSelected)=
      ((V).row i).primitive.selectedChildren := by
  rw [P.quote_donors Z A kind i]
  apply List.map_congr_left
  intro u _
  apply congrArg (fun y=>(_,y))
  unfold childFee due
  congr 1
  apply List.filter_congr
  intro x _
  by_cases m : x∈(JobAt i).originalSelected
  · have r := ((V).row i).date.sampled_todo.mem_iff.mp m
    change decide (x∈(JobAt i).originalSelected)=decide (x∈((V).row i).date.selected)
    simp [m,r]
  · have r : x∉((V).row i).date.selected := fun h=>m (((V).row i).date.sampled_todo.mem_iff.mpr h)
    change decide (x∈(JobAt i).originalSelected)=decide (x∈((V).row i).date.selected)
    simp [m,r]

theorem initial_selected_exact :
    (P.initialRootedQuote Z A kind (List.finRange K)).Perm (P.ledger.flatMap (fun r=>r.2.selectedChildren)) := by
  have a := (P.primitive_order Z A).flatMap_right (fun r=>r.2.selectedChildren)
  rw [List.flatMap_map] at a
  apply List.Perm.trans _ a
  apply List.Perm.of_eq
  unfold initialRootedQuote HeavyDateRoster.TracedRun.originalRootedPrefix
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  exact P.rooted_quote_row Z A kind i

theorem initial_rooted_bound (meter : DonorMeters N)
    (owned : meter.selectedChildren.Perm (P.ledger.flatMap (fun r=>r.2.selectedChildren))) :
    ∀ x,forestLoad (P.initialRootedQuote Z A kind ((V).heavyIds Z A)) x≤forestLoad meter.selectedChildren x := by
  intro x
  rw [DonorMeters.forestLoad_perm (owned.trans (P.initial_selected_exact Z A kind).symm)]
  unfold initialRootedQuote HeavyDateRoster.TracedRun.originalRootedPrefix forestLoad
  rw [mass_flat,mass_flat]
  exact Nat.le_trans (Nat.le_of_eq (DegreeLedger.sum_filter_as_weight _ _ _))
    (DegreeLedger.sum_map_le _ _ _ (fun u _=>by split <;> omega))

structure MountedQuotes (meter : DonorMeters N) (tariff : HeavyDateRoster.GuardTariffs) (d : Nat) : Prop where
  incidence : meter.incidences.Perm (P.initialIncidenceQuote Z A kind)
  roots : ∀ y∈W,forestLoad (P.initialRootedQuote Z A kind ((V).heavyIds Z A)) y≤forestLoad meter.selectedChildren y
  donorCaps : meter.Caps K p
  degreeCaps : ∀ y,forestLoad (P.initialDegreeQuote Z A kind) y≤tariff.degreeStop+tariff.degreeBump
  tipCaps : ∀ y,forestLoad (P.initialTipQuote Z A kind) y≤tariff.tipStop+tariff.tipBump
  degreeTotal : mass (P.initialDegreeQuote Z A kind) Prod.snd+
    mass (((V).heavyIds Z A)++((V).lightIds Z A)) (fun i=>2*(T i).coreGraph.edges.length)≤tariff.degreeStop*((W).length/20)
  tipTotal : mass (P.initialTipQuote Z A kind) Prod.snd+
    mass (((V).heavyIds Z A)++((V).lightIds Z A)) (fun i=>(T i).size)≤tariff.tipStop*((W).length/20)
  incTotal : 10000000000*(mass meter.incidences Prod.snd+
    mass (((V).heavyIds Z A)++((V).lightIds Z A)) (HeavyDateRoster.futureIncidence Z H C))≤K*K
  selectTotal : mass meter.selectedChildren Prod.snd+
    mass (((V).heavyIds Z A)++((V).lightIds Z A)) (HeavyDateRoster.futureSelection Z H C)≤20018*K*K
  spreadTotal : mass meter.spreadChildren Prod.snd≤101*p*d

noncomputable def mount_loop {meter : DonorMeters N} {tariff : HeavyDateRoster.GuardTariffs} {d : Nat}
    (sc : Scale n Paper.R Paper.δ) (initial : P.MountedQuotes Z A kind meter tariff d) :
    HeavyDateRoster.NativeLoop Z H (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
      (back:=P.heavyAmbient Z A) (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind)
      (degreeOther:=[]) (tipOther:=[]) K d (P.initialPassiveQuote Z A kind)
      (((V).heavyIds Z A)++((V).lightIds Z A)) ((V).firstWorld Z A P.trace meter) :=
  ⟨P.mount_guard Z A kind meter initial.incidence tariff (P.quote_slope Z A sc)
    initial.degreeCaps initial.tipCaps,
   ⟨initial.degreeTotal,initial.tipTotal,initial.incTotal,initial.selectTotal,initial.spreadTotal⟩,
    .refl _,P.heavy_light_nodup Z A⟩

set_option maxHeartbeats 2100000 in
theorem execute_heavy_exact_with_caps {meter : DonorMeters N} {tariff : HeavyDateRoster.GuardTariffs} {d μ : Nat}
    (sc : Scale n Paper.R Paper.δ) (initial : P.MountedQuotes Z A kind meter tariff d)
    (dSmall : d≤K)
    (shape : (H).HeavyInitialGeometry Z K A.U W C (10^33) μ ((V).heavyBook Z A) ((V).heavyIds Z A))
    (rates : HeavyDateRoster.NativeMarchScales Z H («C»:=C) (Q:=A.U) («W»:=W) (back:=P.heavyAmbient Z A)
      (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind) K ((V).heavyIds Z A) (P.initialPassiveQuote Z A kind))
    (smallCells : ∀ c,(C c).length≤K/3+1)
    (cellFunds : ∀ c,K*μ≤3*cellCharge c ((H).schedule Z ((V).heavyIds Z A))+27*K) :
    ∃ stop : Z.HeavyWorld K, ∃ run : (H).TracedRun Z C A.U W (K*333/1000) ((V).heavyIds Z A)
        ((V).firstWorld Z A P.trace meter) stop,
      ∃ last : HeavyDateRoster.NativeLoop Z H (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
        (back:=P.heavyAmbient Z A) (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind)
        (degreeOther:=[]) (tipOther:=[]) K d (P.initialPassiveQuote Z A kind) ((V).lightIds Z A) stop,
      stop.meter.Caps K p ∧
      (last.guard.tipBook.Perm ((run.completed Z).flatMap (fun r=>r.2.tips)++P.initialTipQuote Z A kind)) ∧
      (last.guard.degreeBook.Perm ((run.completed Z).flatMap (fun r=>r.2.degrees)++P.initialDegreeQuote Z A kind)) ∧
      (∀ c x,x∈C c→μ-10*K≤stop.loads x ∧ stop.loads x≤μ+22*K) ∧
      (∀ x y : Fin N,x≠y→Series (fun i=>if x∈stop.pairs.selected i ∧ y∈stop.pairs.atGuest i then
        forestLoad (run.selected_issued Z (fun _=>[]) i) x else 0)≤9*K) := by
  let world := (V).firstWorld Z A P.trace meter
  let state := (V).firstState Z A P.trace meter initial.donorCaps kind
  let once := P.mount_loop Z A kind sc initial
  obtain ⟨stop,run,⟨state'⟩,last,tips,degree⟩ :=
    HeavyDateRoster.run_native_heavy_books Z H shape rates dSmall state once
  have nd : ((V).heavyIds Z A).Nodup := (List.nodup_finRange _).filter _
  have preprice (x : Fin N) (xm : x∈A.U) :
      P.initialHeadQuote Z A kind x+stop.loads x≤10^41*K := by
    have b := rates.head x xm
    have d := (HeavyDateRoster.stored_heavy_bounds Z H shape state').1 x
    calc
      P.initialHeadQuote Z A kind x+stop.loads x≤10^33*K+10031*K := Nat.add_le_add b d
      _ = (10^33+10031)*K := (Nat.add_mul _ _ _).symm
      _ ≤ 10^41*K := Nat.mul_le_mul_right _ (by decide +kernel)
  have rev (x : Fin N) (xm : x∈A.U) : 10000000000*(targetsInto (Z.internalDebits++stop.paid) W x).length≤K := by
    have q := last.guard.reverse_rate Z H K rfl rates.reverse preprice x xm
    have z := Nat.le_trans (Nat.mul_le_mul_right _ (by decide +kernel : 10000000000≤10^90))
      (Nat.le_trans (Nat.mul_le_mul_left _ q) (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _))
    exact z
  have ratesOut := HeavyDateRoster.certified_terminal_loads Z H shape run state' rfl nd smallCells cellFunds initial.roots rev
  refine ⟨stop,run,last,state'.wholeDonor,?_,?_,ratesOut,?_⟩
  · rw [←run.completed_tips Z]; exact tips
  · rw [←run.completed_degrees Z]; exact degree
  intro x y ne
  exact HeavyDateRoster.TracedRun.selected_heavy_overlap Z run (fun _=>[]) (fun _=>rfl)
    (fun _=>List.nil_sublist _) (fun _ _ h=>False.elim (List.not_mem_nil h)) shape.jump ne

set_option maxHeartbeats 2100000 in
theorem execute_heavy_exact {meter : DonorMeters N} {tariff : HeavyDateRoster.GuardTariffs} {d μ : Nat}
    (sc : Scale n Paper.R Paper.δ) (initial : P.MountedQuotes Z A kind meter tariff d)
    (dSmall : d≤K)
    (shape : (H).HeavyInitialGeometry Z K A.U W C (10^33) μ ((V).heavyBook Z A) ((V).heavyIds Z A))
    (rates : HeavyDateRoster.NativeMarchScales Z H («C»:=C) (Q:=A.U) («W»:=W) (back:=P.heavyAmbient Z A)
      (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind) K ((V).heavyIds Z A) (P.initialPassiveQuote Z A kind))
    (smallCells : ∀ c,(C c).length≤K/3+1)
    (cellFunds : ∀ c,K*μ≤3*cellCharge c ((H).schedule Z ((V).heavyIds Z A))+27*K) :
    ∃ stop : Z.HeavyWorld K, ∃ run : (H).TracedRun Z C A.U W (K*333/1000) ((V).heavyIds Z A)
        ((V).firstWorld Z A P.trace meter) stop,
      ∃ last : HeavyDateRoster.NativeLoop Z H (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
        (back:=P.heavyAmbient Z A) (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind)
        (degreeOther:=[]) (tipOther:=[]) K d (P.initialPassiveQuote Z A kind) ((V).lightIds Z A) stop,
      (last.guard.tipBook.Perm ((run.completed Z).flatMap (fun r=>r.2.tips)++P.initialTipQuote Z A kind)) ∧
      (last.guard.degreeBook.Perm ((run.completed Z).flatMap (fun r=>r.2.degrees)++P.initialDegreeQuote Z A kind)) ∧
      (∀ c x,x∈C c→μ-10*K≤stop.loads x ∧ stop.loads x≤μ+22*K) ∧
      (∀ x y : Fin N,x≠y→Series (fun i=>if x∈stop.pairs.selected i ∧ y∈stop.pairs.atGuest i then
        forestLoad (run.selected_issued Z (fun _=>[]) i) x else 0)≤9*K) := by
  obtain ⟨stop,run,last,_,tips,degree,bounds,overlap⟩ :=
    P.execute_heavy_exact_with_caps Z A kind sc initial dSmall shape rates smallCells cellFunds
  exact ⟨stop,run,last,tips,degree,bounds,overlap⟩

set_option maxHeartbeats 2100000 in
theorem execute_heavy {meter : DonorMeters N} {tariff : HeavyDateRoster.GuardTariffs} {d μ : Nat}
    (sc : Scale n Paper.R Paper.δ) (initial : P.MountedQuotes Z A kind meter tariff d)
    (dSmall : d≤K)
    (shape : (H).HeavyInitialGeometry Z K A.U W C (10^33) μ ((V).heavyBook Z A) ((V).heavyIds Z A))
    (rates : HeavyDateRoster.NativeMarchScales Z H («C»:=C) (Q:=A.U) («W»:=W) (back:=P.heavyAmbient Z A)
      (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind) K ((V).heavyIds Z A) (P.initialPassiveQuote Z A kind))
    (smallCells : ∀ c,(C c).length≤K/3+1)
    (cellFunds : ∀ c,K*μ≤3*cellCharge c ((H).schedule Z ((V).heavyIds Z A))+27*K) :
    ∃ stop : Z.HeavyWorld K, ∃ run : (H).TracedRun Z C A.U W (K*333/1000) ((V).heavyIds Z A)
        ((V).firstWorld Z A P.trace meter) stop,
      Nonempty (HeavyDateRoster.NativeLoop Z H (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
        (back:=P.heavyAmbient Z A) (tariff:=tariff) (baseHeads:=P.initialHeadQuote Z A kind)
        (degreeOther:=[]) (tipOther:=[]) K d (P.initialPassiveQuote Z A kind) ((V).lightIds Z A) stop) ∧
      (∀ c x,x∈C c→μ-10*K≤stop.loads x ∧ stop.loads x≤μ+22*K) ∧
      (∀ x y : Fin N,x≠y→Series (fun i=>if x∈stop.pairs.selected i ∧ y∈stop.pairs.atGuest i then
        forestLoad (run.selected_issued Z (fun _=>[]) i) x else 0)≤9*K) := by
  obtain ⟨stop,run,last,_,_,bounds,overlap⟩ := P.execute_heavy_exact Z A kind sc initial dSmall shape rates smallCells cellFunds
  exact ⟨stop,run,⟨last⟩,bounds,overlap⟩

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
