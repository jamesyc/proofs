module
public import BHPT.SmallCoreExceptionalLightFamilyEntries
public import BHPT.SmallCoreExceptionalLightOccupation

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem HeavyDatedJob.LightChoice.Payment.one_head_jump {T : Tree} {J : Z.HeavyDatedJob T}
    {E : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))}
    {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment) (x : Fin (m+1+p))
    (lim : Nat) (short : ∀ u∈J.originalSelected,tipCount T u≤lim) :
    mass B.original.events (fun e=>if e.label=x then e.weight else 0)≤lim := by
  have held := paid_load C.walk J.originalSelected J.originalAux x
    (J.tagged_original Z) J.fixedAux B.original.draws B.original.events B.original.last B.original.read
  have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have cap := load_single _ x lim (siteBook_injective B.original.last.frame J.originalSelected J.originalAux nd)
    (by
      intro b bm
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp bm
      change (if u∈J.originalSelected then tipCount T u else 0)≤lim
      split
      · exact short _ (by assumption)
      · exact Nat.zero_le _)
  omega

theorem LightWorld.advance_load_cap {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
    (S : Z.LightWorld (t:=t)) (i : Fin t) {Q W qBan wBan : List (Fin (m+1+p))}
    {C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W qBan wBan} (B : C.Payment)
    (s : Nat) (under : ¬S.alert Z Q (10200*s))
    (jump : ∀ u∈(jobs i).originalSelected,tipCount (fam i) u≤9*s) :
    ∀ x∈Q,(S.advance Z jobs i B).load Z x≤10300*s := by
  intro x hx
  have before : S.load Z x≤10200*s := Nat.le_of_not_gt (fun bad=>under ⟨x,hx,bad⟩)
  have paid := B.one_head_jump Z x (9*s) jump
  unfold LightWorld.load at before ⊢
  change S.oldLoad x+mass (S.paidMarks++B.original.events.map (LightMark.fromDate i)) (LightMark.single x)≤_
  rw [mass_append_exact,←Nat.add_assoc]
  have same : mass (B.original.events.map (LightMark.fromDate i)) (LightMark.single x)=
      mass B.original.events (fun e=>if e.label=x then e.weight else 0) := by
    unfold mass
    rw [List.map_map]
    rfl
  rw [same]
  omega

variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} (pairs : HeavyPairBook t (Fin (m+1+p)))

/-- First directional events are charged by occupied guest rows;
the return direction is charged by each earlier selected weight
times the remaining offers in its own guest. These bounds hold
also for a run frozen after the last safe guest. -/
theorem LightRun.pair_entry_budget {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (L : Z.LightRun (jobs Z A cols) Q W I S U)
    (x y : Fin (m+1+p)) (yq : y∈Q) (apart : x≠y)
    (K0 maxRow : Nat) (k0 : 0<K0) (floor : 0<333*Q.length/1000)
    (old : ∀ i,∀ u∈(jobs Z A cols i).old,(jobs Z A cols i).seed.image u∈Q→u∈(jobs Z A cols i).originalAux)
    (off : ∀ x∈W,x∉Q)
    (wt : ∀ i∈I,mass (jobs Z A cols i).originalSelected (tipCount (trees i))≤maxRow)
    (min : ∀ i∈I,∀ u∈(jobs Z A cols i).originalSelected,K0≤tipCount (trees i) u) :
    let q := ((333*Q.length/1000:Nat):Rat)
    let g := fun v : Option (LightMark t (m+1+p)) => ((v.map (LightMark.pair x y)).getD 0:Rat)
    let occ := mass (L.completedRows Z pairs) (fun r=>completedOccup Z r y)
    rowMass (L.paidEntries Z (jobs Z A cols) Q W) (fun e=>e.center g)≤
      ((maxRow*occ:Nat):Rat)/q+
        ((maxRow/K0:Nat):Rat)*((mass U.paidMarks (LightMark.single x):Rat)-
          (mass S.paidMarks (LightMark.single x):Rat))/q := by
  let q := ((333*Q.length/1000:Nat):Rat)
  let g := fun v : Option (LightMark t (m+1+p)) => ((v.map (LightMark.pair x y)).getD 0:Rat)
  have q0 : 0<q := Rat.natCast_pos.mpr floor
  have qn : 0≤q⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr q0)
  induction L with
  | done =>
    change 0≤((maxRow*0:Nat):Rat)/q+
      ((maxRow/K0:Nat):Rat)*((mass _ _ :Rat)-(mass _ _ :Rat))/q
    simp [Rat.div_def,Rat.sub_eq_add_neg]
    grind
  | @step i I S U qBan wBan C B rest ih =>
    have tail := ih (fun j h=>wt j (List.mem_cons_of_mem _ h)) (fun j h=>min j (List.mem_cons_of_mem _ h))
    let row := CompletedRow.ofPostNative Z A (S.postNative Z (jobs Z A cols) pairs i B)
    let occ := completedOccup Z ⟨i,row⟩ y
    have units : B.original.events.length≤maxRow/K0 := by
      rw [B.event_count Z]
      apply (Nat.le_div_iff_mul_le k0).mpr
      have h := DegreeLedger.sum_map_le (jobs Z A cols i).originalSelected (fun _=>K0)
        (tipCount (trees i)) (fun u h=>min i List.mem_cons_self u h)
      change mass (jobs Z A cols i).originalSelected (fun _=>K0)≤_ at h
      rw [mass_const] at h
      rw [Nat.mul_comm]
      exact Nat.le_trans h (wt i List.mem_cons_self)
    have masks : planted (siteBook B.original.last.frame (jobs Z A cols i).originalSelected
        (jobs Z A cols i).originalAux) y ↔
        y∈(jobs Z A cols i).fullLive.map B.original.last.frame.image := by
      unfold planted siteBook
      rw [List.map_map]
      constructor
      · intro h
        obtain ⟨u,um,e⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨u,(List.mem_filter.mp um).1,e⟩
      · intro h
        obtain ⟨u,um,e⟩ := List.mem_map.mp h
        have r := (B.creditAfter Z (old i) off).visible u um (e.symm ▸ yq)
        exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨um,decide_eq_true (List.mem_append.mp r)⟩,e⟩
    have early : (if planted (siteBook B.original.last.frame (jobs Z A cols i).originalSelected
          (jobs Z A cols i).originalAux) y then mass B.original.events NamedEvent.weight else 0)≤maxRow*occ := by
      unfold occ completedOccup
      change _≤maxRow*(if y∈(jobs Z A cols i).fullLive.map B.original.last.frame.image then 1 else 0)
      by_cases h : planted (siteBook B.original.last.frame (jobs Z A cols i).originalSelected
          (jobs Z A cols i).originalAux) y
      · rw [ite_eq_left h,ite_eq_left (masks.mp h),Nat.mul_one,B.event_stock Z]
        exact wt i List.mem_cons_self
      · simp only [ite_eq_right h,Nat.zero_le]
    let added := mass B.original.events (fun e=>if e.label=x then e.weight else 0)
    have now := B.actual_date_pair_mean Z x y apart floor
    have head := paid_load C.walk (jobs Z A cols i).originalSelected (jobs Z A cols i).originalAux x
      ((jobs Z A cols i).tagged_original Z) (jobs Z A cols i).fixedAux
      B.original.draws B.original.events B.original.last B.original.read
    have zero : Light.load (siteBook ((jobs Z A cols i).seed.reopenOwn (Z.internalDebits++S.history))
        (jobs Z A cols i).originalSelected (jobs Z A cols i).originalAux) x=0 := by
      rw [site_book_weight]
      rw [show ((jobs Z A cols i).old.filter (fun u=>decide (u∈(jobs Z A cols i).originalSelected)))=[] from
        List.filter_eq_nil_iff.mpr (fun u um h=>(jobs Z A cols i).selected_not_old Z u (of_decide_eq_true h) um)]
      rfl
    rw [zero,Nat.add_zero] at head
    change added=Light.load (siteBook B.original.last.frame (jobs Z A cols i).originalSelected
      (jobs Z A cols i).originalAux) x at head
    have castEarly := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr early) qn
    have castLate := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right added units)) qn
    dsimp only at now tail ⊢
    rw [←head] at now
    have subtotal : rowMass (C.rawTape.entries B.original.draws)
        (fun e=>e.center (fun z=>(increment z.before x y z.label z.weight:Rat)))≤
        ((maxRow*occ:Nat):Rat)/q+((maxRow/K0:Nat):Rat)*(added:Rat)/q := by
      apply Rat.le_trans now
      simp only [Rat.div_def,←Rat.natCast_mul]
      by_cases h : planted (siteBook B.original.last.frame (jobs Z A cols i).originalSelected
          (jobs Z A cols i).originalAux) y
      · simp only [h,ite_true] at castEarly ⊢
        grind
      · simp only [h,ite_false] at castEarly ⊢
        grind
    rw [paidEntries]
    simp only [rowMass,List.map_append,List.sum_append,List.map_map]
    change rowMass (C.rawTape.entries B.original.draws) _+rowMass (rest.paidEntries Z _ Q W) _≤_
    have headRead : rowMass (C.rawTape.entries B.original.draws)
        ((fun e=>e.center g) ∘ fun e=>e.mapEvent (fun a=>some (LightMark.fromDate i a))) =
      rowMass (C.rawTape.entries B.original.draws)
        (fun e=>e.center (fun z=>(increment z.before x y z.label z.weight:Rat))) := rfl
    rw [headRead]
    have events : mass (S.advance Z (jobs Z A cols) i B).paidMarks (LightMark.single x)=
        mass S.paidMarks (LightMark.single x)+added := by
      change mass (S.paidMarks++B.original.events.map (LightMark.fromDate i)) (LightMark.single x)=_
      rw [mass_append_exact]
      unfold added mass
      rw [List.map_map]
      rfl
    rw [events,Rat.natCast_add] at tail
    change _≤((maxRow*(occ+mass (rest.completedRows Z pairs) (fun row=>completedOccup Z row y)):Nat):Rat)/q+
        ((maxRow/K0:Nat):Rat)*((mass U.paidMarks (LightMark.single x):Rat)-(mass S.paidMarks (LightMark.single x):Rat))/q
    rw [Nat.mul_add,Rat.natCast_add]
    simp only [Rat.div_def,Rat.add_mul,Rat.mul_add,Rat.sub_eq_add_neg,Rat.neg_add,Rat.mul_neg,Rat.neg_mul] at subtotal tail ⊢
    have combined := Rat.le_trans (Rat.add_le_add_right.mpr subtotal) (Rat.add_le_add_left.mpr tail)
    apply Rat.le_trans combined
    grind

end BHPT.SmallCore.Regular.Layout
