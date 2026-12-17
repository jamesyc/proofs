module
public import BHPT.SmallCoreExceptionalHeavyMounted
public import BHPT.SmallCoreSelectedNamedGeometry
public import BHPT.SmallCoreSelectedJointBalance
public import BHPT.SmallCoreSpreadEntry

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy ExceptionalSpread Regular.Layout.SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "V" => (P.family Z A)
local notation "T" => (fun i : Fin K=>Z.exceptionalFamily (A.U.get i))
local notation "C" => (SelectedInputFamily.cells Z A)
local notation "bc" => (coreBudget n Paper.R)
variable (kind : ∀ i : Fin A.U.length,Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
local notation "H" => (SelectedInputFamily.roster Z A V kind)
local notation "JobAt" => (HeavyDateRoster.jobs Z H C)
local notation "indices" => (SelectedInputFamily.heavyIds Z A V++SelectedInputFamily.lightIds Z A V)

private theorem all_types : (indices).Perm (List.finRange K) := by
  apply (List.perm_ext_iff_of_nodup (P.heavy_light_nodup Z A) (List.nodup_finRange _)).mpr
  intro i
  classical
  simp only [SelectedInputFamily.heavyIds,SelectedInputFamily.lightIds,List.mem_append,List.mem_filter,List.mem_finRange,true_and]
  cases (V).heavy i <;> simp

private theorem actual_core_rate
    {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k : Nat} (I : Z.SpreadStart A B k) (i : Fin K) :
    2*(T i).coreGraph.edges.length≤2*bc :=
  Nat.mul_le_mul_left _ (Z.exceptional_profile I.scale I.ok A.peel.remain _ (List.get_mem _ _)).2.2.2

private theorem old_inc_mass :
    mass (P.initialIncidenceQuote Z A kind) Prod.snd ≤
      mass (List.finRange K) (HeavyDateRoster.futureIncidence Z H C) := by
  unfold initialIncidenceQuote beginningRows
  rw [List.flatMap_map,mass_flat]
  apply DegreeLedger.sum_map_le
  intro i _
  let J := JobAt i
  let Tv := T i
  have all := ((V).row i).date.allCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have old := ((V).row i).date.oldNames.nodup_iff.mp (List.nodup_append.mp all).1
  have nd : J.old.Nodup := (P.reseed_names Z A kind i).nodup_iff.mpr old
  exact (DonorMeters.original_donor_totals J.seed W J.root J.originalSelected J.originalAux [] nd
    (List.nodup_append.mp J.marked).1 List.nodup_nil).1

private theorem all_future_incidence (sc : Scale n Paper.R Paper.δ)
    (prices : (V).Prices Z A) (sizes : ∀ i,mass (JobAt i).originalSelected (tipCount (T i))≤10009*K) :
    10^200*mass (List.finRange K) (HeavyDateRoster.futureIncidence Z H C)≤10^40*(K*K) := by
  have mass_mul {α : Type} (I : List α) (f : α→Nat) :
      10^200*mass I f=mass I (fun a=>10^200*f a) := by
    induction I with
    | nil => simp [mass]
    | cons a I ih =>
      change 10^200*(f a+mass I f)=10^200*f a+mass I _
      rw [Nat.mul_add,ih]
  rw [mass_mul]
  have h : mass (List.finRange K) (fun _=>10^40*K)=10^40*(K*K) := by
    rw [mass_const,List.length_finRange,Nat.mul_assoc]
  rw [←h]
  apply DegreeLedger.sum_map_le
  intro i _
  let J := JobAt i
  have a : mass J.originalAux (tipCount (T i))≤10^33*K := by
    have r := prices.row i
    change mass ((V).row i).date.aux (tipCount (T i))≤_
    simpa only [NativeSelectedInput.primitive,PrimitiveBill.fromDate,mass,List.map_map,Function.comp_def] using r
  unfold HeavyDateRoster.futureIncidence
  rw [mass_mul]
  have bounded : mass (J.originalSelected++J.originalAux) (fun u=>10^200*(T i).coreGraph.degree u)≤
    mass (J.originalSelected++J.originalAux) (tipCount (T i)) := by
    apply DegreeLedger.sum_map_le
    intro u um
    apply P.quote_slope Z A sc i u
    rcases List.mem_append.mp um with s|a
    · exact List.mem_append_left _ (((V).row i).date.sampled_todo.mem_iff.mp s)
    · exact List.mem_append_right _ a
  apply Nat.le_trans bounded
  rw [mass_append_exact]
  exact Nat.le_trans (Nat.add_le_add (sizes i) a) (by
      rw [←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide +kernel))

structure TrueOpeningQuotes (meter : DonorMeters N) (degreeBook tipBook : List (Fin N×Nat))
    (k d : Nat) : Prop where
  incidence : meter.incidences.Perm (P.ledger.flatMap (fun r=>r.2.incidences))
  selected : meter.selectedChildren.Perm (P.ledger.flatMap (fun r=>r.2.selectedChildren))
  degree : degreeBook.Perm (P.ledger.flatMap (fun r=>r.2.coreDegrees))
  tips : tipBook.Perm (P.ledger.flatMap (fun r=>r.2.donor))
  donorCaps : meter.Caps K p
  degreeCaps : ∀ y,forestLoad degreeBook y≤(W).length/8
  tipCaps : ∀ y,forestLoad tipBook y≤tipStop n+k/2
  degreeTotal : mass degreeBook Prod.snd≤2*bc*K
  tipTotal : mass tipBook Prod.snd≤k*K
  selectedTotal : mass meter.selectedChildren Prod.snd≤10009*K*K
  spreadTotal : mass meter.spreadChildren Prod.snd≤101*p*d

set_option maxHeartbeats 2400000 in
theorem mount_quotes {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k d : Nat}
    (I : Z.SpreadStart A B k) (prices : (V).Prices Z A)
    (M : DonorMeters N) (D C₀ : List (Fin N×Nat)) (input : TrueOpeningQuotes Z A P M D C₀ k d) :
    P.MountedQuotes Z A kind M (SelectedInputFamily.actualTariff Z k) d := by
  have degree := (P.initial_degree_exact Z A kind).trans input.degree.symm
  have tips := (P.initial_tips_exact Z A kind).trans input.tips.symm
  have owned := input.incidence.trans (P.initial_incidence_exact Z A kind).symm
  have ids := P.all_types Z A
  have eq {f : Fin K→Nat} : mass indices f=mass (List.finRange K) f := (ids.map f).sum_nat
  have sumMax {f : Fin K→Nat} {d : Nat} (each : ∀ i,f i≤d) : mass indices f≤d*K := by
    rw [eq]
    refine Nat.le_trans (DegreeLedger.sum_map_le _ _ (fun _=>d) (fun i _=>each i)) ?_
    change mass (List.finRange K) (fun _=>d)≤_
    rw [mass_const,List.length_finRange]
    exact Nat.le_refl _
  have base := (I.envelope Z A B)
  have Ksmall : K≤Z.roster.debris.length := by
    have S := A.peel.remain_sublist_native.length_le
    simpa only [exceptionActive,List.length_map] using S
  have coreSum := sumMax (actual_core_rate Z A I)
  have tipSum : mass indices (fun i=>(T i).size)≤k*K :=
    sumMax (fun i=>I.sizes _ (A.peel.remain (List.get_mem _ i)))
  have ineq := (degree.map Prod.snd).sum_nat
  have teq := (tips.map Prod.snd).sum_nat
  have de : mass (P.initialDegreeQuote Z A kind) Prod.snd=mass D Prod.snd := ineq
  have ti : mass (P.initialTipQuote Z A kind) Prod.snd=mass C₀ Prod.snd := teq
  have initS : ∀ i,mass (JobAt i).originalSelected (tipCount (T i))≤10009*K := by
    intro i
    rw [show mass (JobAt i).originalSelected (tipCount (T i))=mass ((V).row i).date.selected (tipCount (T i))
      from ((((V).row i).date.sampled_todo).map (tipCount (T i))).sum_nat]
    exact (((V).row i).chosen_weight_bracket (SelectedInputFamily.bounds Z A I.shape)).2
  refine ⟨owned,(fun x _=>P.initial_rooted_bound Z A kind M input.selected x),input.donorCaps,?_,?_,?_,?_,?_,?_,input.spreadTotal⟩
  · intro y
    rw [DonorMeters.forestLoad_perm degree]
    have v := input.degreeCaps y
    change _≤(W).length/6+bc
    omega
  · intro y
    rw [DonorMeters.forestLoad_perm tips]
    exact input.tipCaps y
  · rw [de]
    have curr := input.degreeTotal
    have ample : 4*K*bc≤((W).length/6)*((W).length/20) := by
      apply Nat.mul_le_mul
      · have bank := base.2.2
        have n : 24≤(10^108:Nat) := by decide +kernel
        have r := Nat.le_trans (Nat.mul_le_mul_right _ n) bank
        omega
      · have bank := base.2.2
        have n : 20≤(10^108:Nat) := by decide +kernel
        have r := Nat.le_trans (Nat.mul_le_mul_right _ n) bank
        omega
    have h : 2*bc*K+2*bc*K=4*K*bc := by
      rw [show (4:Nat)=2+2 by decide,Nat.add_mul,Nat.add_mul]
      ac_rfl
    change _≤((W).length/6)*((W).length/20)
    exact Nat.le_trans (Nat.add_le_add curr coreSum) (h.symm ▸ ample)
  · rw [ti]
    have curr := input.tipTotal
    have ample := Paper.actual_spread_tip_budget Z I.βlarge I.scale base.1
      (old:=k*K) (any:=K) (Nat.mul_le_mul I.pay Ksmall) Ksmall
    change _≤tipStop n*((W).length/20)
    exact Nat.le_trans (Nat.add_le_add curr tipSum) (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right K I.pay) _)
      (Nat.le_trans ample (Nat.mul_le_mul_left _ (show (W).length/100≤(W).length/20 by omega))))
  · rw [eq]
    let fees := mass (List.finRange K) (HeavyDateRoster.futureIncidence Z H C)
    have paid : mass M.incidences Prod.snd≤fees := Nat.le_trans (Nat.le_of_eq ((owned.map Prod.snd).sum_nat)) (P.old_inc_mass Z A kind)
    have scaled := P.all_future_incidence Z A kind I.scale prices initS
    have upper : 10000000000*(fees+fees)≤K*K := by
      apply Nat.le_of_mul_le_mul_left (c:=10^40) _ (by decide +kernel)
      have fact : 10^40*(10000000000*(fees+fees))=(2*10^50)*fees := by
        rw [←Nat.two_mul,←Nat.mul_assoc,←Nat.mul_assoc]
      rw [fact]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide +kernel : 2*10^50≤10^200)) scaled
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right paid _)) upper
  · have x := input.selectedTotal
    have y := sumMax initS
    exact Nat.le_trans (Nat.add_le_add x y) (by
      change 10009*K*K+10009*K*K≤20018*K*K
      rw [show (20018:Nat)=10009+10009 by decide,Nat.add_mul,Nat.add_mul]; exact Nat.le_refl _)


set_option maxHeartbeats 2500000 in
/-- All heavy stages use the immutable typed native prefix and the jointly chosen layout.
The returned light continuation still carries the exact same guard and original live frames. -/
theorem execute_from_true_entry_with_caps {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k d : Nat}
    (I : Z.SpreadStart A B k) (M : DonorMeters N) (D C₀ : List (Fin N×Nat))
    (quote : TrueOpeningQuotes Z A P M D C₀ k d) (dSmall : d≤K) :
    ∃ (kind : ∀ i : Fin K,Fin (T i).order→Fin 3) (μ ν : Nat),
      let hRoster := SelectedInputFamily.roster Z A V kind
      (10000*K≤μ+ν ∧ μ+ν≤10009*K) ∧
      (V).Fair Z A (V).heavy kind μ 27 ∧
      (V).Fair Z A (fun i=> !(V).heavy i) kind ν 27 ∧
      ∃ stop : Z.HeavyWorld K, ∃ run : hRoster.TracedRun Z C A.U W (K*333/1000) ((V).heavyIds Z A)
          ((V).firstWorld Z A P.trace M) stop,
        ∃ last : HeavyDateRoster.NativeLoop Z hRoster (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
          (back:=P.heavyAmbient Z A) (tariff:=SelectedInputFamily.actualTariff Z k)
          (baseHeads:=P.initialHeadQuote Z A kind) (degreeOther:=[]) (tipOther:=[])
          K d (P.initialPassiveQuote Z A kind) ((V).lightIds Z A) stop,
        stop.meter.Caps K p ∧
        (last.guard.tipBook.Perm ((run.completed Z).flatMap (fun r=>r.2.tips)++P.initialTipQuote Z A kind)) ∧
        (last.guard.degreeBook.Perm ((run.completed Z).flatMap (fun r=>r.2.degrees)++P.initialDegreeQuote Z A kind)) ∧
        (∀ c x,x∈C c→μ-10*K≤stop.loads x ∧ stop.loads x≤μ+22*K) ∧
        (∀ x y : Fin N,x≠y→Series (fun i=>if x∈stop.pairs.selected i ∧ y∈stop.pairs.atGuest i then
          forestLoad (run.selected_issued Z (fun _=>[]) i) x else 0)≤9*K) := by
  have nonempty : A.U≠[] := by
    have h := I.shape
    intro e
    rw [e,List.length_nil] at h
    omega
  have deep := Z.actual_deep_roster A.peel I.scale I.ok nonempty I.shape
  let prices := P.prices Z A
  obtain ⟨kind,μ,ν,geometry,bracket,heavy,light⟩ := (V).joint_geometry Z A (shape:=I.shape) prices deep
  let opening := P.mount_quotes Z A kind I prices M D C₀ quote
  let rates := (V).native_scales Z A B I prices (P.ambient_scope Z A) kind
    (P.initialHeadQuote Z A kind) (P.initialPassiveQuote Z A kind)
    (fun x _=>P.head_quote_bound Z A kind x) (fun x _=>P.passive_quote_bound Z A kind I.scale x)
  have smallCells (c : Fin 3) : (C c).length≤K/3+1 := by
    change ((cellRoster K c).map fun i=>A.U.get i).length≤_
    rw [List.length_map]
    exact (cellRoster_verified K c).2.2
  exact ⟨kind,μ,ν,bracket,heavy,light,P.execute_heavy_exact_with_caps Z A kind I.scale opening dSmall geometry rates
    smallCells (fun c=>(heavy.2 c).2)⟩

set_option maxHeartbeats 2500000 in
theorem execute_from_true_entry {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k d : Nat}
    (I : Z.SpreadStart A B k) (M : DonorMeters N) (D C₀ : List (Fin N×Nat))
    (quote : TrueOpeningQuotes Z A P M D C₀ k d) (dSmall : d≤K) :
    ∃ (kind : ∀ i : Fin K,Fin (T i).order→Fin 3) (μ ν : Nat),
      let hRoster := SelectedInputFamily.roster Z A V kind
      (10000*K≤μ+ν ∧ μ+ν≤10009*K) ∧
      (V).Fair Z A (V).heavy kind μ 27 ∧
      (V).Fair Z A (fun i=> !(V).heavy i) kind ν 27 ∧
      ∃ stop : Z.HeavyWorld K, ∃ run : hRoster.TracedRun Z C A.U W (K*333/1000) ((V).heavyIds Z A)
          ((V).firstWorld Z A P.trace M) stop,
        ∃ last : HeavyDateRoster.NativeLoop Z hRoster (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
          (back:=P.heavyAmbient Z A) (tariff:=SelectedInputFamily.actualTariff Z k)
          (baseHeads:=P.initialHeadQuote Z A kind) (degreeOther:=[]) (tipOther:=[])
          K d (P.initialPassiveQuote Z A kind) ((V).lightIds Z A) stop,
        (last.guard.tipBook.Perm ((run.completed Z).flatMap (fun r=>r.2.tips)++P.initialTipQuote Z A kind)) ∧
        (last.guard.degreeBook.Perm ((run.completed Z).flatMap (fun r=>r.2.degrees)++P.initialDegreeQuote Z A kind)) ∧
        (∀ c x,x∈C c→μ-10*K≤stop.loads x ∧ stop.loads x≤μ+22*K) ∧
        (∀ x y : Fin N,x≠y→Series (fun i=>if x∈stop.pairs.selected i ∧ y∈stop.pairs.atGuest i then
          forestLoad (run.selected_issued Z (fun _=>[]) i) x else 0)≤9*K) := by
  obtain ⟨kind,μ,ν,bracket,heavy,light,stop,run,last,_,tips,degree,bounds,overlap⟩ :=
    P.execute_from_true_entry_with_caps Z A I M D C₀ quote dSmall
  exact ⟨kind,μ,ν,bracket,heavy,light,stop,run,last,tips,degree,bounds,overlap⟩

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
