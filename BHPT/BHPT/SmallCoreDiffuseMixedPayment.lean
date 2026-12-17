module
public import BHPT.SmallCoreDiffuseMixedCounts

@[expose] public section

/-! Non-tiny exceptional arcs in VL §4 use the same physical sample,
post-sample trace, owner roster, core-complement graph, and original
pending-leaf IDs as the ordinary Hall rows. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
open Weighted.Hybrid.TinyTape MaskCoins.Wide MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {E : Ledger F 3} (h : FullCore E.block)

private theorem trace_protected {P : SampleFactorial.PoolLayout b p}
    {X Y : Ledger F r} {L : List (Task F p r)} {word : List (Fin b)}
    (trace : Trace P (.owners C.owners) X L word Y) (start : X.block.Protected C.owners) :
    Y.block.Protected C.owners := by
  induction trace with
  | done => exact start
  | step S t L fit a tr E rest ih =>
    let record := (one P (.owners C.owners) S t fit a).recorded
    exact ih (record.owner_choice_kept C.owners (C.labels.roster_nodup C.design) start
      (t.base P) (LoadCaps.guard S.usage t.active t.cap) a.property)

private def normal (C : Prepared F (exactMean F) ρ) (i : Fin b) : Bool :=
  decide (i∉C.labels.all)

private theorem native_ordinary_normal (e : Copy h.frames)
    (yes : (A.nativeRows h).ordinary e=true) :
    normal C ((MultiLeaf.copies h.frames).left e)=true := by
  let s := parentOf h.frames e
  have row : e∈atParent h.frames s := (at_parent_iff _).mpr rfl
  have guest := (ticket_parent_names _ row).1
  have ord : s.2∈A.ordinarySites s.1 := of_decide_eq_true yes
  have non := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).1).1
  simp [normal,guest,non]

private theorem original_owner_stock (kept : C.initial.KeepsOriginal E.block)
    (i x : Fin b) (owns : (A.nativeRows h).owner x i=true) :
    C.threshold≤((A.nativeRows h).candidates x i [] false).length := by
  apply C.actual_owner_ticket_stock E.block kept h.root h.anchor h.branch h.only_core (A.nativeRows h)
  · intro e owner
    cases a : (A.nativeRows h).ordinary e
    · rfl
    · have no := A.native_ordinary_normal h e a
      have fail := (of_decide_eq_true no) (show (MultiLeaf.copies h.frames).left e∈C.labels.all from owner)
      exact False.elim fail
  · intro e live
    let s := parentOf h.frames e
    change decide (s.2∈A.goodList s.1)=false
    apply decide_eq_false
    intro inGood
    exact (A.prefix_core s.1 s.2 (List.mem_filter.mp inGood).1).2 live
  · exact of_decide_eq_true owns

private theorem owners_two_blocked (protect : E.block.Protected C.owners) (x y : Fin b)
    (ne : x≠y) :
    (((List.finRange b).filter (fun i => !normal C i)).filter (fun i => decide
      ((A.nativeRows h).owner x i=true ∧ ¬(A.nativeRows h).permitted i y=true))).length≤2 := by
  let L := ((List.finRange b).filter (fun i => !normal C i)).filter (fun i => decide
      ((A.nativeRows h).owner x i=true ∧ ¬(A.nativeRows h).permitted i y=true))
  have nd : L.Nodup := ((List.nodup_finRange _).filter _).filter _
  have sub : L⊆E.block.ownersAt C.owners x y := by
    intro i im
    have tests := of_decide_eq_true (List.mem_filter.mp im).2
    have own : i∈C.owners x := of_decide_eq_true tests.1
    have occ : y∈E.block.occupied i := by
      by_cases yes : y∈E.block.occupied i
      · exact yes
      · exact False.elim (tests.2 (decide_eq_true yes))
    exact List.mem_filter.mpr ⟨own,decide_eq_true occ⟩
  exact Nat.le_trans (nd.length_le_of_subset sub) (protect x y ne)

private theorem native_expands (I : List (Fin b)) (nd : I.Nodup)
    (size : expansionCeiling*I.length≤b) :
    3*I.length≤(Hall.neighbors (fun x i => (A.nativeRows h).owner x i=true) I
        ((List.finRange b).filter (fun i => !normal C i))).length := by
  let a := Hall.neighbors (fun x i => i∈C.owners x) I C.labels.all
  let k := (List.finRange b).filter (fun i => !normal C i)
  let z := Hall.neighbors (fun x i => (A.nativeRows h).owner x i=true) I k
  have an := Hall.neighbors_nodup (fun x i => i∈C.owners x) I C.labels.all_nodup
  have sub : a⊆z := by
    intro i im
    obtain ⟨all,x,xm,own⟩ := (Hall.mem_neighbors (fun x i => i∈C.owners x)).mp im
    exact (Hall.mem_neighbors (fun x i => (A.nativeRows h).owner x i=true)).mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,by simp [normal,all]⟩,
      x,xm,decide_eq_true own⟩
  exact Nat.le_trans (C.labels.expands C.design I nd size) (an.length_le_of_subset sub)

private theorem nonowner_in_same_mask (large : 462≤b) (mask : Fin b→Fin b→Bool)
    {X : Ledger F 3} {st pt : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace (postLayout b large mask) (.owners C.owners)
      (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (i y : Fin b) (ordinary : i∉C.labels.all) (ym : y∈E.block.occupied i) :
    mask i y=true := by
  have seedmask : ∀ j, j∉C.labels.all→∀ x∈C.initial.occupied j,mask j x=true := by
    intro j o x xm
    have none : C.initial.live j=[] := C.labels.initial_other C.design C.supply j o
    obtain ⟨u,um,_⟩ := List.mem_map.mp xm
    exact False.elim (List.not_mem_nil (none ▸ um))
  have xp := trace_membership sample (fun j => j∉C.labels.all) seedmask
  exact trace_membership post (fun j => j∉C.labels.all) xp i ordinary y ym

/-- The physical per-head incoming bound needs only the cap on the
number of original guest cores already occupying a host. It does
not assume independent placements or a newly sampled owner graph. -/
theorem native_exceptional_incoming (t0 : 0<exactMean F)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (micro : 1000*R^100*T≤b) (big : 1000000≤R)
    (users : ∀ y,(E.block.usersOf y).length≤PaperPressure.K R*T) (y : Fin b) :
    (exceptionalIncoming h.openGraph E.block.occupied (A.ordinaryWeight h) y).length≤
      b/expansionCeiling := by
  have small := exceptional_incoming_capacity h.openGraph E.block.occupied (A.ordinaryWeight h) y
    (fun x i => (A.ordinary_weight_bounds h x i t0).1)
    (fun i => A.ordinary_weight_guest h i t0 (upper i))
  have u : ((List.finRange b).filter
      (fun i => decide (y∈E.block.occupied i))).length≤PaperPressure.K R*T := users y
  exact Nat.le_trans small (Nat.le_trans (Nat.mul_le_mul_left _ u)
    (incoming_owner_budget R T b b big (Nat.le_refl _) micro))

/-- Pay the native non-tiny internal graph from the actual successful
ordinary run and wide mask. In particular, neither exceptional
capacity nor the owner Hall matching is an extra hypothesis. -/
theorem compiled_nontiny_internal_payment
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st pt : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace (postLayout b large mask) (.owners C.owners)
      (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/2)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (within : (b:Rat)≤(5:Rat)/100*exactMean F)
    (big : 1000000≤R) (micro : 1000*R^100*T≤b)
    (users : ∀ y,(E.block.usersOf y).length≤PaperPressure.K R*T)
    (τ0 : 0<(C.threshold:Rat)/exactMean F)
    (τsmall : (C.threshold:Rat)/exactMean F≤(1:Rat)/1000)
    (maskRank : ∀ D : List (Fin b),D.Nodup→D.length=Moments.rank ((C.threshold:Rat)/exactMean F)→
      MaskCoins.Wide.commonCount D mask≤2*(b:Rat)*sigma^Moments.rank ((C.threshold:Rat)/exactMean F))
    (band : ∀ x,(90:Rat)/100*exactMean F≤A.goodBook E (A.postTasks ip) A.ordinaryFlag x ∧
      (A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat)≤(11:Rat)/10*exactMean F)
    (cells : ∀ i j,(mass (A.ordinarySites i) (fun u => if ip i u=j then tipCount (F i) u else 0):Rat)
      ≤(49:Rat)/1000*exactMean F)
    (expand : ∀ I Y : List (Fin b),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
        (SampleFactorial.originalHits (A.scaledReads ρ0) st I (SampleFactorial.complementary Y)).sum) :
    ∃ paid,A.InternalPaid h paid := by
  let G := h.openGraph
  let S := E.block.occupied
  let W := A.ordinaryWeight h
  let t := exactMean F
  let τ := (C.threshold:Rat)/t
  have kept : C.initial.KeepsOriginal E.block := fun i u h0 => by
    obtain ⟨mid,atX⟩ := sample.keeps_original i u h0
    obtain ⟨fit,atE⟩ := post.keeps_original i u mid
    exact ⟨fit,atE.trans atX⟩
  have atX : X.block.Protected C.owners := trace_protected (C:=C) sample
    (show (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3).block.Protected C.owners from C.safe_start.1)
  have safe : E.block.Protected C.owners := trace_protected (C:=C) post atX
  have space : 2*(b:Rat)≤t := by grind
  have out (x : Fin b) : ((exceptionalOutgoing G S W x).length:Rat)≤τ*t := by
    refine exceptional_outgoing_capacity G S W mask x τ t τ0 τsmall space
      (fun i => A.ordinary_weight_bounds h x i t0) ?_ ?_ maskRank
    · rw [A.ordinary_weight_total h x,A.native_tail_count ip h x]
      apply Rat.le_of_mul_le_mul_right _ t0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
      exact (band x).2
    · intro i y yy nz
      exact A.nonowner_in_same_mask ip large mask sample post i y (A.ordinary_nonowner h nz) yy
  have load (y : Fin b) (x : Fin b) (_ : x∈TicketRows.ordinaryIncoming G S W y) :
      (90:Rat)/100*t≤((A.nativeRows h).near x).length := by
    rw [A.native_tail_count ip h x]
    exact (band x).1
  have blocked (y : Fin b) (x : Fin b) (xm : x∈TicketRows.ordinaryIncoming G S W y) :
      (((A.nativeRows h).blocked x y).length:Rat)≤(10:Rat)/100*t := by
    have c := (TicketRows.ordinary_incoming_iff G S W y x).mp xm
    have no : ¬(1:Rat)/10≤conflict S W x y :=
      fun e => c.2 ((exceptional_incoming_iff G S W x y).mpr ⟨c.1,e⟩)
    change ¬(1:Rat)/10≤conflict E.block.occupied (A.ordinaryWeight h) x y at no
    rw [A.ordinary_weight_conflict h] at no
    have e := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.mp no)) (Rat.le_of_lt t0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)] at e
    rwa [show (10:Rat)/100=(1:Rat)/10 by decide +kernel]
  obtain ⟨paid,D,cover,nd,clear⟩ := (A.nativeRows h).all_mixed_internal G S W (normal C)
    (A.native_ordinary_normal h) τ t t0 within out load blocked
    (fun i j => by rw [A.native_guest_cell_count ip h post rfl i j]; exact cells i j)
    (fun _ _ _ i _ own => by
      change (C.threshold:Rat)/t*t≤_
      rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
      exact Rat.natCast_le_natCast.mpr (A.original_owner_stock h kept i _ own))
    (fun y I nd sub => by
      apply A.native_expands h I nd
      have d := nd.length_le_of_subset sub
      have a := A.native_exceptional_incoming h t0 upper micro big users y
      have l := Nat.le_trans d a
      unfold expansionCeiling at *
      have out := (Nat.le_div_iff_mul_le (by decide : 0<10000000000)).mp l
      simpa [Nat.mul_comm] using out)
    (fun y x ex => A.owners_two_blocked h safe x y
      (Graph.adj_ne ((incoming_iff G y x).mp ((exceptional_incoming_iff G S W x y).mp ex).1).1))
  have unused (e : Copy h.frames) (em : e∈paid.map Prod.fst) :
      (A.nativeRows h).sample e=false := by
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp em
    exact clear v vm
  obtain ⟨xr,xu⟩ := sample.paid_originals C.safe_start.2.1 C.safe_start.2.2.1
  obtain ⟨er,eu⟩ := post.paid_originals xr xu
  exact ⟨paid,D,((cover.map Subtype.val).append_left _).trans (h.physical_partition er eu),nd,unused,
    A.native_residual_expansion h t0 ρ0 ρsmall tip sample post.keeps_original expand _ unused⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
