module
public import BHPT.SmallCoreExceptionalHeavyColumn
public import BHPT.SmallCoreNativeCrossRates

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.HeavyTrace
open Assisted RegularGreedy DiffuseOwner SiteInventory Regular.Layout.SpreadMarch
variable {w g : Nat} {T : Tree} {H : Graph w}
variable {D : List (Edge w)} {i : Fin g}
variable {cell : Fin T.order→List (Fin w)} {W : List (Fin w)} {root : Fin T.order}
variable {B : HeavyPairBook g (Fin w)} {names : List (Fin T.order)} {moves : List (Move w)}
variable {live : List (Fin T.order)} (f : PartialEmbedding T.graph H live)

/-- Recover the original name from the exact chronological row. Distinct
names prevent two failed moves from billing the same original child. -/
theorem missed_names_witnesses
    (M : Omissions D i cell W root (tipCount T) B f.image names moves)
    (P : List (Fin w)) (h : Fin w) (hm : h∈P)
    (which : ∀ u,cell u=P ∨ h∉cell u ∧ ∀ x∈cell u,x∉P) :
    ∃ bad : List (Fin T.order), bad.Sublist names ∧
      mass bad (tipCount T)=weight ((moves.filter (inCell P)).filter (fun e=> !allowedAt h e)) ∧
      ∀ s∈bad, i∈pairBlockedGuests B h ∨
        ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth root u<T.graph.depth root s ∧
          f.image u∈targetsInto D W h := by
  classical
  induction M with
  | nil => exact ⟨[],.slnil,rfl,by simp⟩
  | @cons s ss e es step tail ih =>
    obtain ⟨bad,ssub,eq,claim⟩ := ih
    have without (drop : ((!allowedAt h e) && (inCell P e))=false) :
        mass bad (tipCount T)=weight (((e::es).filter (inCell P)).filter (fun e=> !allowedAt h e)) := by
      rw [List.filter_filter] at eq ⊢
      simp only [List.filter_cons,drop,Bool.false_eq_true,ite_false]
      exact eq
    by_cases trouble : ((!allowedAt h e) && (inCell P e))=true
    · obtain ⟨missed,atRoom⟩ := Bool.and_eq_true_iff.mp trouble
      have eqCell : cell s=P := (which s).resolve_right
        (fun r=>r.2 _ step.inCell ((of_decide_eq_true atRoom)))
      have badh : h∉e.allowed := by simpa [allowedAt] using missed
      refine ⟨s::bad,.cons_cons _ ssub,?_,?_⟩
      · rw [List.filter_filter] at eq ⊢
        simp only [List.filter_cons,trouble,ite_true,weight,mass,List.map_cons,List.sum_cons]
        rw [step.vertexWeight]
        exact congrArg (Nat.add (tipCount T s)) eq
      · intro u um
        rcases List.mem_cons.mp um with e'|rest
        · subst u; exact step.missed h (eqCell.symm ▸ hm) badh
        · exact claim u rest
    · have nh : ((!allowedAt h e) && (inCell P e))=false := by
        cases h : ((!allowedAt h e) && (inCell P e)) <;> simp_all
      exact ⟨bad,.cons _ ssub,without nh,claim⟩

/-- If this row is not charged to pair/injection, the missing selected
weights can be assigned to actual rooted parent addresses. At a fixed
donor the bill is bounded by the original named child fee. -/
theorem donor_omission_row
    (h : Fin w) {bad : List (Fin T.order)} (bn : bad.Nodup) (sub : bad⊆names)
    (full : T.coreLabels⊆live) (selectedCore : names⊆T.coreLabels)
    (paid : ∀ s∈bad,∃ u∈T.coreLabels,T.graph.Adj u s ∧
      T.graph.depth root u<T.graph.depth root s ∧ f.image u∈targetsInto D W h)
    (nd : D.Nodup) :
    ∃ fees : Fin w→Nat,
      mass bad (tipCount T)=mass (targetsInto D W h) fees ∧
      ∀ y∈W,fees y≤forestLoad (prepay f W (childFee T root names)) y := by
  classical
  let parent : Fin T.order→Fin T.order := fun s=>if hs : s∈bad then Classical.choose (paid s hs) else s
  have parentFacts (s : Fin T.order) (hs : s∈bad) :
      parent s∈T.coreLabels ∧ T.graph.Adj (parent s) s ∧
      T.graph.depth root (parent s)<T.graph.depth root s ∧ f.image (parent s)∈targetsInto D W h := by
    simpa only [parent,dite_eq_left hs] using Classical.choose_spec (paid s hs)
  let fees := fun y=>mass (bucket bad (fun s=>f.image (parent s)) y) (tipCount T)
  refine ⟨fees,?_,?_⟩
  · have size : (targetsInto D W h).Nodup := (debit_targets_nodup nd h).filter _
    have eq := mass_weighted_bucket (targetsInto D W h) size bad (fun s=>f.image (parent s)) (tipCount T)
    rw [List.filter_eq_self.mpr (fun s hm=>decide_eq_true (parentFacts s hm).2.2.2)] at eq
    exact eq.symm
  · intro y yw
    apply DonorMeters.lost_children_at_donor f W root names bad bn parent _ y yw
    intro s hs
    obtain ⟨u,edge,earlier,_⟩ := parentFacts s hs
    refine ⟨full u,List.mem_filter.mpr ⟨?_,decide_eq_true (sub hs)⟩⟩
    exact (children_iff T root [] _ _).mpr
      ⟨⟨selectedCore (sub hs),List.not_mem_nil⟩,edge,earlier⟩

end BHPT.SmallCore.ExceptionalSelected.HeavyTrace

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k}

namespace HeavyDateRoster.TracedRun
variable {A : Z.HeavyDateRoster trees} {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}
    {floor : Nat} {I : List (Fin k)} {start stop : Z.HeavyWorld k}

theorem paid_subset (run : TracedRun Z A C Q W floor I start stop) : start.paid⊆stop.paid := by
  induction run with
  | done => exact fun _ h=>h
  | add _ row tail ih =>
    exact fun a hm=>ih ((row.paid.exact.mem_iff).mpr (List.mem_append_left _ hm))

theorem pairs_subset (run : TracedRun Z A C Q W floor I start stop) : ∀ i,start.pairs.atGuest i⊆stop.pairs.atGuest i := by
  induction run with
  | done => exact fun _ _ h=>h
  | @add i _ _ _ ban row tail ih =>
    intro j x hm
    apply ih j
    by_cases e : j=i
    · subst j; rw [row.paid.atI]; exact List.mem_append_right _ hm
    · rw [(row.paid.rest j e).1]; exact hm

noncomputable def moves : {I : List (Fin k)}→{start stop : Z.HeavyWorld k}→
    TracedRun Z A C Q W floor I start stop →List (Move N)
  
  | _,_,_,.done _ => []
  | _,_,_,.add _ row tail => row.paid.bill++moves tail

noncomputable def rootedBill : {I : List (Fin k)}→{start stop : Z.HeavyWorld k}→
    TracedRun Z A C Q W floor I start stop →List (Fin N×Nat)
  
  | _,_,_,.done _ => []
  | _,_,_,.add _ row tail =>
    Regular.Layout.SpreadMarch.prepay row.paid.placement W
      (Regular.Layout.SpreadMarch.childFee _ (A.date _).root (jobs Z A C _).originalSelected)++
      rootedBill tail

open SiteInventory Regular.Layout.SpreadMarch in
set_option maxHeartbeats 1500000 in
theorem omitted_column_fees
    (run : TracedRun Z A C Q W floor I start stop) (c : Fin 3) (h : Fin N)
    (inCell : h∈C c) (separate : ∀ a b,a≠b→∀ x∈C a,x∉C b)
    (keys : I.Nodup)
    (weights : ∀ i∈I,mass (jobs Z A C i).originalSelected (tipCount (trees i))≤guestMax)
    (unique : (Z.internalDebits++stop.paid).Nodup) :
    weight ((run.moves Z |>.filter (RegularGreedy.inCell (C c))).filter (fun e=> !allowedAt h e)) ≤
      mass I (fun i=>if i∈pairBlockedGuests stop.pairs h then guestMax else 0) +
        mass (targetsInto (Z.internalDebits++stop.paid) W h) (forestLoad (run.rootedBill Z) ·) := by
  classical
  induction run with
  | done => simp [moves,rootedBill,weight,mass]
  | @add i rest orig stop ban row tail ih =>
    let T := trees i
    let J := jobs Z A C i
    let f := row.paid.placement
    let endTape := Z.internalDebits++stop.paid
    let targets := targetsInto endTape W h
    let nextFee := prepay f W (childFee T J.root J.originalSelected)
    let fees := fun y=>forestLoad nextFee y
    let tailFees := fun y=>forestLoad (tail.rootedBill Z) y
    have same_gear : ∀ s,J.cell s=C c ∨ h∉J.cell s ∧ ∀ x∈J.cell s,x∉C c := by
      intro s
      by_cases hit : A.kind i s=c
      · exact .inl (congrArg C hit)
      · exact .inr ⟨fun found=>separate _ _ hit h found inCell,separate _ _ hit⟩
    obtain ⟨bad,hsub,missed,reason⟩ := HeavyTrace.missed_names_witnesses f row.blame (C c) h inCell same_gear
    have nn : J.originalSelected.Nodup := (List.nodup_append.mp J.marked).1
    have tailTest := ih (List.nodup_cons.mp keys).2 (fun j hm=>weights j (List.mem_cons_of_mem _ hm)) unique
    have oldTape : orig.paid⊆stop.paid := by
      intro e em
      apply tail.paid_subset Z
      exact row.paid.exact.mem_iff.mpr (List.mem_append_left _ em)
    have paidNow :
        weight ((row.paid.bill.filter (RegularGreedy.inCell (C c))).filter (fun e=> !allowedAt h e))≤
        (if i∈pairBlockedGuests stop.pairs h then guestMax else 0)+mass targets fees := by
      rw [←missed]
      by_cases atBook : i∈pairBlockedGuests stop.pairs h
      · rw [ite_eq_left atBook]
        exact Nat.le_trans (mass_sub (hsub.nodup nn) nn hsub.subset _) (Nat.le_trans (weights i List.mem_cons_self) (Nat.le_add_right _ _))
      · rw [ite_eq_right atBook,Nat.zero_add]
        have donor (s : Fin T.order) (sm : s∈bad) :
            ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth J.root u<T.graph.depth J.root s ∧
              f.image u∈targets := by
          rcases reason s sm with pair|⟨u,um,edge,depth,hm⟩
          · exact False.elim (atBook (guest_book_mono row.paid.nextBook stop.pairs (tail.pairs_subset Z) _ pair))
          · refine ⟨u,um,edge,depth,target_iff.mpr ⟨?_,(target_iff.mp hm).2⟩⟩
            obtain ⟨e,used,name⟩ := List.mem_map.mp (target_iff.mp hm).1
            have raw := (List.mem_filter.mp used).1
            have union : (Z.internalDebits++orig.paid)⊆endTape :=
              fun e z => (List.mem_append.mp z).elim (List.mem_append_left _) (fun t=>List.mem_append_right _ (oldTape t))
            exact List.mem_map.mpr ⟨e,union raw,name⟩
        obtain ⟨last,lread,debt⟩ := HeavyTrace.donor_omission_row f h (hsub.nodup nn) hsub.subset
          (fun _ h=>J.fullCore.mem_iff.mpr h)
          (fun _ h=>J.fullCore.mem_iff.mp (HeavyDatedJob.Receipt.todo_to_live Z (J:=J) _ (by
            apply (roster_split _ _).mpr
            exact .inl (J.selectedExact.symm ▸ h))))
          donor unique
        rw [show mass bad (tipCount T)=mass targets last from lread]
        exact DegreeLedger.sum_map_le _ _ _ (fun y ym=>debt y (target_iff.mp ym).2)
    change weight (((row.paid.bill++tail.moves Z).filter _).filter _)≤_
    rw [List.filter_append,List.filter_append]
    unfold weight
    rw [mass_append_exact]
    change _≤(if i∈pairBlockedGuests stop.pairs h then guestMax else 0)+_+
      mass targets (forestLoad (nextFee++tail.rootedBill Z) ·)
    have add_eq : (forestLoad (nextFee++tail.rootedBill Z) ·)=(fun y=>fees y+tailFees y) := by
      funext y; exact mass_append_exact _ _ _
    rw [add_eq,show mass targets (fun y=>fees y+tailFees y)=mass targets fees+mass targets tailFees from
      mass_add _ _ _]
    let each := (if i∈pairBlockedGuests stop.pairs h then guestMax else 0)
    let restSum := mass rest (fun i=>if i∈pairBlockedGuests stop.pairs h then guestMax else 0)
    change _≤(each+restSum)+(mass targets fees+mass targets tailFees)
    have combine := Nat.add_le_add paidNow tailTest
    change _≤(each+mass targets fees)+(restSum+mass targets tailFees) at combine
    exact (show (each+mass targets fees)+(restSum+mass targets tailFees)=
      (each+restSum)+(mass targets fees+mass targets tailFees) by ac_rfl) ▸ combine

theorem moves_finish (run : TracedRun Z A C Q W floor I start stop) :
    final start.loads (run.moves Z)=stop.loads := by
  induction run with
  | done => rfl
  | add _ row tail ih =>
    change final _ (row.paid.bill++tail.moves Z)=_
    rw [final_append]
    exact ih

theorem moves_legal (run : TracedRun Z A C Q W floor I start stop) :
    Legal start.loads (run.moves Z) := by
  have join {S : Fin N→Nat} {L K : List (Move N)}
      (p₀ : Legal S L) (p₁ : Legal (final S L) K) : Legal S (L++K) := by
    induction p₀ with
    | done => exact p₁
    | step S e L he min rest ih =>
      exact .step S e _ he min (ih p₁)
  induction run with
  | done => exact .done _
  | add _ row tail ih => exact join row.paid.greedy ih

theorem moves_schedule (run : TracedRun Z A C Q W floor I start stop) :
    PaidByCell C floor (run.moves Z) (schedule Z A I) := by
  have join {L K : List (Move N)} {M N' : List ScheduledWeight}
      (p₀ : PaidByCell C floor L M) (p₁ : PaidByCell C floor K N') :
      PaidByCell C floor (L++K) (M++N') := by
    induction p₀ with
    | nil => exact p₁
    | cons a b c d e _ ih => exact .cons a b c d e ih
  induction run with
  | done => exact .nil
  | @add i rest orig stop ban row tail ih =>
    have part := tagged_from_original (A.kind i) (tipCount (trees i))
      row.paid.framed row.paid.charged (legal_chosen row.paid.greedy)
    exact join part ih

open Regular.Layout.SpreadMarch in
noncomputable def originalRootedPrefix (A : Z.HeavyDateRoster trees)
    (C : Fin 3→List (Fin N)) (W : List (Fin N)) (I : List (Fin k)) : List (Fin N×Nat) :=
  I.flatMap fun i=>
    let J := jobs Z A C i
    prepay J.seed W (childFee _ J.root J.originalSelected)

open Regular.Layout.SpreadMarch in
theorem original_rooted_credit (run : TracedRun Z A C Q W floor I start stop) (y : Fin N) :
    forestLoad (run.rootedBill Z) y + forestLoad start.meter.selectedChildren y =
      forestLoad (originalRootedPrefix Z A C W I) y + forestLoad stop.meter.selectedChildren y := by
  induction run with
  | done => rfl
  | @add i rest orig stop ban row tail ih =>
    let J := jobs Z A C i
    let R := row.paid
    let source := childFee (trees i) J.root J.originalSelected
    let old := prepay J.seed W source
    let delta := prepay (R.newOriginal Z) W source
    let whole := prepay R.placement W source
    have names : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
      change (J.todo.reverse.map Prod.fst++J.old).Perm _
      exact ((List.reverse_perm _).map _).append_right _
    have split := DonorMeters.prepay_original_append R.placement J.seed (R.newOriginal Z) W source names
      R.preserved (fun _ _=>rfl)
    have eq : forestLoad whole y=forestLoad delta y+forestLoad old y :=
      (DonorMeters.forestLoad_perm split y).trans (mass_append_exact _ _ _)
    have eh : forestLoad (R.nextMeter Z orig.meter).selectedChildren y=
        forestLoad delta y+forestLoad orig.meter.selectedChildren y :=
      mass_append_exact _ _ _
    change forestLoad (whole++tail.rootedBill Z) y+_=
      forestLoad (old++originalRootedPrefix Z A C W rest) y+_
    unfold forestLoad at ⊢
    rw [mass_append_exact,mass_append_exact]
    change forestLoad whole y+forestLoad (tail.rootedBill Z) y+forestLoad orig.meter.selectedChildren y =
      forestLoad old y+forestLoad (originalRootedPrefix Z A C W rest) y+forestLoad stop.meter.selectedChildren y
    change forestLoad (tail.rootedBill Z) y+forestLoad (R.nextMeter Z orig.meter).selectedChildren y=
      forestLoad (originalRootedPrefix Z A C W rest) y+forestLoad stop.meter.selectedChildren y at ih
    rw [eh] at ih
    rw [eq]
    omega

theorem rooted_bill_le_settled (run : TracedRun Z A C Q W floor I start stop)
    (initial : ∀ y∈W,forestLoad (originalRootedPrefix Z A C W I) y≤forestLoad start.meter.selectedChildren y) :
    ∀ y∈W,forestLoad (run.rootedBill Z) y≤forestLoad stop.meter.selectedChildren y := by
  intro y yw
  have h := original_rooted_credit Z run y
  have paid := initial y yw
  omega

theorem fixed_head_omission_triangle
    (run : TracedRun Z A C Q W floor I start stop) (c : Fin 3) (h : Fin N)
    (atC : h∈C c) (separate : ∀ a b,a≠b→∀ x∈C a,x∉C b)
    (unique : I.Nodup)
    (weights : ∀ i∈I,mass (jobs Z A C i).originalSelected (tipCount (trees i))≤10009*size)
    (origin : ∀ y∈W,forestLoad (originalRootedPrefix Z A C W I) y≤forestLoad start.meter.selectedChildren y)
    (caps : stop.meter.Caps size p)
    (pairCut : 10000*((pairBlockedGuests stop.pairs h).length*(10009*size))≤size*size)
    (degreeCut : 10000000000*(targetsInto (Z.internalDebits++stop.paid) W h).length≤size) :
    1000*weight ((run.moves Z |>.filter (RegularGreedy.inCell (C c))).filter (fun e=> !allowedAt h e))≤size*size := by
  let E := targetsInto (Z.internalDebits++stop.paid) W h
  have total := omitted_column_fees Z run c h atC separate unique weights
    (stop.timeline.disjoint Z Z.internal_debits_nodup)
  have credit := rooted_bill_le_settled Z run origin
  let C' := I.filter (fun i=>decide (i∈pairBlockedGuests stop.pairs h))
  have each : (mass I (fun i=>if i∈pairBlockedGuests stop.pairs h then 10009*size else 0))≤
    (pairBlockedGuests stop.pairs h).length*(10009*size) := by
    have meas := DegreeLedger.sum_filter_as_weight I (fun i=>decide (i∈pairBlockedGuests stop.pairs h)) (fun _=>10009*size)
    change mass C' (fun _=>10009*size)=_ at meas
    simp only [decide_eq_true_eq] at meas
    have eq : mass C' (fun _=>10009*size)=mass I (fun i=>if i∈pairBlockedGuests stop.pairs h then 10009*size else 0) := meas
    rw [←eq,mass_const,Nat.mul_comm]
    have nd : C'.Nodup := unique.filter _
    exact Nat.mul_le_mul_right _ (nd.length_le_of_subset (fun _ h=>of_decide_eq_true (List.mem_filter.mp h).2))
  have donor : mass E (forestLoad (run.rootedBill Z) ·)≤E.length*(2000000*size) := by
    have z := DegreeLedger.sum_map_le E (forestLoad (run.rootedBill Z) ·) (fun _=>2000000*size)
      (fun y h=>Nat.le_trans (credit y (target_iff.mp h).2) ((DonorMeters.donor_stop_bounds caps).2.1 y))
    change _≤mass E _ at z
    rwa [mass_const,Nat.mul_comm (2000000*size) E.length] at z
  have d : 10000*(E.length*(2000000*size))≤2*(size*size) := by
    have mul := Nat.mul_le_mul_right (2*size) degreeCut
    have eq : 10000*(E.length*(2000000*size))=(10000000000*E.length)*(2*size) := by
      rw [show (2000000:Nat)=2*1000000 by decide,show (10000000000:Nat)=10000*1000000 by decide]
      ac_rfl
    rw [eq]
    change (10000000000*E.length)*(2*size)≤_
    exact Nat.le_trans mul (Nat.le_of_eq (by ac_rfl))
  have all := Nat.le_trans total (Nat.add_le_add each donor)
  have scaled := Nat.mul_le_mul_left 10000 all
  rw [Nat.mul_add] at scaled
  omega

theorem terminal_heavy_floor
    (run : TracedRun Z A C Q W (size*333/1000) I start stop)
    (c : Fin 3) (x : Fin N) (owns : x∈C c)
    (zero : start.loads=fun _=>0) (big : 1000000≤size) (mean : μ≤10009*size)
    (cells : ∀ c,(C c).Nodup) (separate : ∀ a b,a≠b→∀ y∈C a,y∉C b)
    (small : (C c).length≤size/3+1)
    (jump : ∀ r∈schedule Z A I,r.2≤9*size)
    (cellMass : size*μ≤3*cellCharge c (schedule Z A I)+27*size)
    (missed : 1000*weight ((run.moves Z |>.filter (RegularGreedy.inCell (C c))).filter (fun e=> !allowedAt x e))≤size*size) :
    μ-10*size≤stop.loads x := by
  by_cases hm : 10*size≤μ
  · have witness := run.moves_schedule Z
    have law := run.moves_legal Z
    rw [zero] at law
    have fin := run.moves_finish Z
    rw [zero] at fin
    rw [←fin]
    have lift (e : Move N) (em : e∈run.moves Z) (ex : x∈e.allowed) : e.host∈C c := by
      have sense {L : List (Move N)} {t : List ScheduledWeight}
          (log : PaidByCell C (size*333/1000) L t) :
          ∀ e∈L,e.host∈C c ∨ x∉e.allowed := by
        induction log with
        | nil => simp
        | @cons v t L ts _ h subset _ _ log ih =>
          intro a am
          rcases List.mem_cons.mp am with eq|rest
          · subst a
            by_cases ct : t.1=c
            · exact .inl (ct ▸ h)
            · exact .inr (fun hx=>separate _ _ ct _ (subset hx) owns)
          · exact ih _ rest
      exact (sense witness e em).resolve_right (fun h=>h ex)
    have read := witness.cell_sum separate c
    exact cell_lower law (C c) (cells c) x (9*size)
      (weight (((run.moves Z).filter (RegularGreedy.inCell (C c))).filter (fun e=> !allowedAt x e))) (μ-10*size)
      (List.length_pos_of_mem owns) (witness.jumps jump) lift (Nat.le_refl _)
      (read.symm ▸ heavy_cell_lower_numbers big hm mean small cellMass missed)
  · have z : μ-10*size=0 := by omega
    rw [z]
    exact Nat.zero_le _

end HeavyDateRoster.TracedRun

end BHPT.SmallCore.Regular.Layout
