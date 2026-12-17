module
public import BHPT.TerminalNativeBoardMenu
public import BHPT.AtomAnchorPhysical
public import BHPT.TerminalScaffoldPalette
public import BHPT.AtomBulkFinishConditional

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor

private theorem stick_picks_single {α : Type} [DecidableEq α] (L : List α) (a : α) (h : a∈L) :
    stickChoice (fun b => decide (b=a)) L=some a := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    by_cases e : b=a
    · subst b; simp [stickChoice]
    · have m : a∈L := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp [stickChoice,e,ih m]

variable {v g : Nat} {B : NativeBank v g} {C : SColorScale} (T : SColorTargets B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

/-- Nonterminal ordinary ink can appear at a kept, pin-vacant slot
even when the slot is already occupied by the old skeleton. The
palette has no old-slot argument. -/
theorem ordinary_ink_at_open_status (st : BulkStatus v g) (i : Fin g) (y : Fin v)
    (kept : (st (guestSlotPort i y)).protectedBit=false)
    (vac : (st (guestSlotPort i y)).vacant=true) :
    ∃ σ : BulkTape v g 5, (T.bulkPaint t scale protect).color st σ (guestSlotPort i y)=some 0 := by
  let u := guestSlotPort i y
  let S := (T.bulkPaint t scale protect).stock u
  have want : 0<S.wanted 0 := by
    change 0<T.want u 0
    rw [T.slot_colors]
    exact (T.other_floors y y i).2.2.2.1
  have h : 0<S.full (some 0) := by
    change 0<S.onOrdinary 0
    unfold ColorStock.onOrdinary
    have eq : S.prepaid 0=0 := by
      unfold ColorStock.prepaid
      exact ite_eq_right (by decide : (0:Fin 5)≠1)
    rw [eq]
    have d : S.wanted 0-0=S.wanted 0 := by grind
    rw [d]
    exact Rat.mul_pos want (Rat.inv_pos.mpr S.denom_pos)
  have q : some 0∈S.positivePalette := List.mem_filter.mpr ⟨color_alphabet_mem _,decide_eq_true h⟩
  let σ : BulkTape v g 5 := fun b => decide (b.2=some 0)
  exact ⟨σ,by
    unfold BulkPaint.color ColorStock.finiteChoice
    rw [kept,vac]
    change (stickChoice (fun b => decide (b=some 0)) S.positivePalette).join=some 0
    rw [stick_picks_single _ _ q]
    rfl⟩

/-- Direct witness against unscoped admission. The same board paint
and the same status can give a color on a globally banned slot.
This is not a failure of the geometrically admissible atom law. -/
theorem global_admission_fails_at_banned_slot {S : AtomTemplate v g}
    (J : BulkMenu S (T.bulkPaint t scale protect)) (st : BulkStatus v g)
    (x : Fin S.free) (y : Fin v) (ban : S.slotOK y=false) (ordinary : J.slot x=0)
    (kept : (st (guestSlotPort S.guest y)).protectedBit=false)
    (vac : (st (guestSlotPort S.guest y)).vacant=true) :
    ∃ σ : BulkTape v g 5, ¬J.Admitted st σ := by
  obtain ⟨σ,tag⟩ := ordinary_ink_at_open_status T t scale protect st S.guest y kept vac
  refine ⟨σ,fun e => ?_⟩
  rw [←ordinary] at tag
  exact Bool.false_ne_true (ban.symm.trans (e.slots x y tag))


namespace BulkMenu
variable {c : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c} (J : BulkMenu S P)
    (st : BulkStatus v g) (σ : BulkTape v g c)

/-- Enforce physical activation on every positive geometrically
registered word. Do not impose permissions on colors that no
positive word can read. -/
def LocalAdmitted : Prop :=
  ∀ R : AtomRealization (beforeActivation S), 0<J.realWeight st σ R.tuple →
    (∀ x,S.slotOK (R.atFree x)=true) ∧
    (∀ e∈S.graph.edges,S.edgeOK (Edge.map R.embedding e)=true)

theorem Admitted.local (a : J.Admitted st σ) : J.LocalAdmitted st σ := by
  intro R p
  have p' : 0<J.provisional.realWeight st σ R.tuple := p
  exact ⟨fun x => a.slots x _ (J.provisional.tape_slot st σ R p' x),
    fun e m => a.edges e m _ (J.provisional.tape_edge st σ R p' e m)⟩

theorem local_realization (a : J.LocalAdmitted st σ) {X : Trace v}
    (len : X.length=S.free) (pos : 0<J.realWeight st σ X) :
    ∃ R : AtomRealization S,tupleRealization S X=some R := by
  have ok := ((J.realized_eq st σ X).resolve_left (Rat.ne_of_gt pos)).2.1
  simp only [legal,provisionalLegal,Bool.and_eq_true] at ok
  have geom := ok.1
  obtain ⟨R,h⟩ := Option.isSome_iff_exists.mp geom
  have q := BulkMenu.tuple_word (S:=beforeActivation S) len h
  obtain ⟨u,v⟩ := a R (q.symm ▸ pos)
  let W : AtomRealization S := ⟨R.embedding,R.attends,u,v⟩
  exact ⟨W,q ▸ W.recovered_by_tuple⟩

theorem no_erasure_local (a : J.LocalAdmitted st σ) : J.erased st σ=0 := by
  unfold erased
  rw [List.map_congr_left (g:=fun _ => 0)]
  · rw [rat_sum_const,Rat.mul_zero]
  intro X m
  by_cases p : 0<J.realWeight st σ X
  · obtain ⟨R,q⟩ := J.local_realization st σ a (label_tuple_length m) p
    rw [q,Option.isSome_some,ite_eq_left rfl]
  · have e := (J.realWeight_bounds st σ X).1
    have z : J.realWeight st σ X=0 := by grind
    rw [z,ite_self]

theorem stock_control_local (a : J.LocalAdmitted st σ) {δ ε : Rat}
    (hit : Box (scoreOf (J.forecast.colorRows P.stock st) σ-J.predicted) δ)
    (short : (J.rejects.length:Rat)*J.ideal.cap≤ε) :
    Box (J.stock st σ-1) (δ+ε) := by
  rw [J.paid_plus_erased,J.no_erasure_local st σ a,Rat.add_zero] at hit
  have low := hit.1
  have high := hit.2
  have loss := J.prediction_loss
  unfold stock
  exact ⟨by grind,by grind⟩

/-- Every weighted query made by the admitted bank consumer has
exactly its original sum under local admission. In particular this
is not a further bound on an omitted family of words. -/
theorem admitted_sum_local (admit : J.LocalAdmitted st σ) (f : Trace v→Rat) :
    ((allAtomRealizations S).map fun R => J.realWeight st σ R.tuple * f R.tuple).sum =
      ((labelTuples v S.free).map fun X => J.realWeight st σ X * f X).sum := by
  suffices ∀ L : List (Trace v), (∀ X∈L,X.length=S.free) →
      ((L.filterMap (tupleRealization S)).map fun R =>
        J.realWeight st σ R.tuple * f R.tuple).sum =
      (L.map fun X => J.realWeight st σ X * f X).sum from
    this (labelTuples v S.free) fun _ h => label_tuple_length h
  intro L
  induction L with
  | nil => intro _;rfl
  | cons X L ih =>
    intro size
    have len := size X (List.mem_cons_self ..)
    have old := ih fun Y m => size Y (List.mem_cons_of_mem X m)
    cases h : tupleRealization S X with
    | none =>
      have z : J.realWeight st σ X=0 := by
        have ge := (J.realWeight_bounds st σ X).1
        by_cases u : 0<J.realWeight st σ X
        · obtain ⟨R,q⟩ := J.local_realization st σ admit len u
          rw [q] at h
          cases h
        · grind
      simp only [List.filterMap_cons,h,List.map_cons,List.sum_cons,z,Rat.zero_mul,Rat.zero_add]
      exact old
    | some R =>
      have word := tuple_word len h
      simp only [List.filterMap_cons,h,List.map_cons,List.sum_cons,word]
      rw [old]

end BulkMenu
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinColor PinMerge
variable {v g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)

/-- An occupied old slot is never a pin candidate. Its bit is hence
reported vacant in the pin-only state on every merge outcome,
regardless of its actual occupancy in the anchor history. -/
theorem pin_vacant_on_old_slot (t d : Nat) (k : NativePort v g→Bool)
    (ω : PlanAddress (B.prepared t k).colored.length→Bool) (i : Fin g) (y : Fin v)
    (old : y∈T.sk i) : (B.portState t d k (guestSlotPort i y) ω).vacant=true := by
  let P := B.prepared t k
  let L := markCopies (fun a : Fin P.colored.length => P.colored[a.val].1)
    (fun e => decide (touch (guestSlotPort i y) e))
  have no : L=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a m
    have copy := B.colored_source t k a
    have copy := Eq.mp (congrArg (fun C => P.colored[a.val].1∈C) T.all) copy
    obtain ⟨r,rm,rl⟩ := List.mem_map.mp copy
    have pass := (mem_roster_pins.mp rm).2
    have banned := (actual_pin_mask_properties X.hub T.old T.sk J.book.pin.exceptional
      T.radius r.hub r.tip pass).choose_spec.1
    have q := of_decide_eq_true (List.mem_filter.mp m).2
    change touch (guestSlotPort i y) (P.colored[a.val].1) at q
    rw [←rl] at q
    rcases q with cross|same
    · have e := congrArg literalPort cross
      rw [guest_slot_literal] at e
      have q : literalPort (PinColor.left r.line)=.inl r.name.edge := literal_left r.name
      rw [q] at e
      contradiction
    · have e := congrArg literalPort same
      rw [guest_slot_literal] at e
      have q : literalPort (PinColor.right r.line)=.inr (r.hub.guest,r.tip) := literal_right r.name
      rw [q] at e
      have k := Prod.mk.inj (Sum.inr.inj e)
      exact banned (k.1 ▸ k.2 ▸ old)
  change !L.any (executePlan P.plan (readPlan ω) d).mask=true
  rw [no]
  rfl

/-- On the actual native bank, an old slot that kept its protection
coin can violate the global admission contract of the installed
operational mask. There is no choice of a second pin draw here. -/
theorem kept_old_slot_failure (t d : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (k : NativePort v g→Bool) (ω : PlanAddress (B.prepared t k).colored.length→Bool)
    {S : AtomTemplate v g} (M : BulkMenu S (T.colors.bulkPaint t scale protect))
    (x : Fin S.free) (y : Fin v) (old : y∈T.sk S.guest)
    (ban : S.slotOK y=false) (ordinary : M.slot x=0) (kept : k (guestSlotPort S.guest y)=true) :
    ∃ σ : BulkTape v g 5, ¬M.Admitted (fun u => B.portState t d k u ω) σ := by
  apply global_admission_fails_at_banned_slot T.colors t scale protect M
    (fun u => B.portState t d k u ω) x y ban ordinary
  · change Bool.not (k (guestSlotPort S.guest y))=false
    rw [kept]
    rfl
  · exact T.pin_vacant_on_old_slot t d k ω S.guest y old

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinColor Nibble Coins
variable {v g K c r : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v)

theorem edge_in_scaffold_palette (e : Edge v) (m : e∈X.skeletonEdges) :
    e.high∈X.scaffoldPalette.forbidden (.inl e.low) := by
  unfold skeletonEdges skeletonBook at m
  rw [List.map_map] at m
  obtain ⟨a,_,eq⟩ := List.mem_map.mp m
  change X.skeletonInstall a=e at eq
  subst e
  let o := a.val
  have spec := (X.skeleton_source_mem.mp a.property).2
  have lo : X.label o.1 o.2.low∈X.occupied o.1 := List.mem_map_of_mem spec.1
  have hi : X.label o.1 o.2.high∈X.occupied o.1 := List.mem_map_of_mem spec.2
  have join {y z : Fin v} (hy : y∈X.occupied o.1) (hz : z∈X.occupied o.1) :
      z∈X.scaffoldPalette.forbidden (.inl y) :=
    List.mem_flatMap.mpr ⟨o.1,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hy⟩,hz⟩
  unfold skeletonInstall
  unfold Edge.low Edge.high Edge.ofDistinct
  split
  next _ => exact join lo hi
  next _ => exact join hi lo

/-- Every positively weighted registered word avoids the physical
old scaffold and its exact occupied guest slots. A color assigned
to an old port never becomes a usable candidate. -/
theorem painted_word_avoids_old {P : BulkPaint v g c} {S : AtomTemplate v g} (J : BulkMenu S P)
    (st : BulkStatus v g) (σ : BulkTape v g c) (prior : Trace v)
    (fence : J.Static (((X.scaffoldPalette.withEarlier X.hub r prior).ground X.hub r).exclusions S))
    (R : AtomRealization (beforeActivation S)) (pos : 0<J.realWeight st σ R.tuple) :
    (∀ x,R.atFree x∉X.occupied S.guest) ∧
    ∀ e∈S.graph.edges,Edge.map R.embedding e∉X.skeletonEdges := by
  let A := X.scaffoldPalette.withEarlier X.hub r prior
  let Q := A.ground X.hub r
  let W := Q.exclusions S
  have least : W.pass R.tuple=true := by
    have ok := ((J.realized_eq st σ R.tuple).resolve_left (Rat.ne_of_gt pos)).2.1
    exact (fence.pass_iff R.tuple_length).mp ok
  obtain ⟨single,pairs⟩ := (W.spec R.tuple).mp least
  have freeMem (x : Fin S.free) : R.atFree x∈R.tuple :=
    (R.mem_tuple_iff _).mpr (List.mem_map_of_mem (List.mem_finRange x))
  have forbiddenPhysical (x y : Fin v) (m : y∈X.scaffoldPalette.forbidden (.inl x)) :
      y∈Q.banned (.inl x) := List.mem_append_right _ m
  constructor
  · intro x old
    have hx : R.atFree x∈Q.banned (.inr S.guest) :=
      List.mem_append_right _ (List.mem_append_left _ old)
    exact single _ (freeMem x) (List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,hx⟩)
  · intro e em old
    let x := R.embedding.toFun e.low
    let y := R.embedding.toFun e.high
    have xM : x∈R.tuple := freeMem ⟨e.low.val,edge_free J.incident e em⟩
    have oldPair₁ := X.edge_in_scaffold_palette _ old
    have oldPair : x∈X.scaffoldPalette.forbidden (.inl y) := by
      have ne : x≠y := fun q => e.low_ne_high (R.embedding.injective q)
      change Edge.ofDistinct x y ne∈X.skeletonEdges at old
      change ((Edge.ofDistinct x y ne).high)∈X.scaffoldPalette.forbidden (.inl (Edge.ofDistinct x y ne).low) at oldPair₁
      by_cases less : x.val<y.val
      · exact X.scaffoldPalette.symmetric y x (by simpa [Edge.ofDistinct,Edge.low,Edge.high,less] using oldPair₁)
      · simpa [Edge.ofDistinct,Edge.low,Edge.high,less] using oldPair₁
    have xy := forbiddenPhysical y x oldPair
    by_cases f : e.high.val<S.free
    · have yM : y∈R.tuple := freeMem ⟨e.high.val,f⟩
      have sym := pairs.imp (S:=fun y x => y≠x→ y∉W.pair x) (fun h _ => h)
      have opp := pairs.imp (S:=fun x y => y≠x→ y∉W.pair x) (fun h _ h' => h (W.flip _ _ h'))
      have n : x≠y := fun h => e.low_ne_high (R.embedding.injective h)
      exact (sym.forall_of_forall_of_flip (fun _ _ z => False.elim (z rfl)) opp xM yM n) xy
    · let a : Fin (beforeActivation S).fixed := ⟨e.high.val-S.free,by
        change _<S.fixed
        have h := e.high.isLt
        omega⟩
      have eqa : Fin.natAdd (beforeActivation S).free a=e.high := Fin.ext (by
        change S.free+(e.high.val-S.free)=e.high.val
        omega)
      have yq : y=S.anchor a := (congrArg R.embedding.toFun eqa).symm.trans (R.attends a)
      have yBase : (.inl y : Name v g)∈bulkBase S :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨S.anchor a,List.mem_map_of_mem (List.mem_finRange a),by rw [yq]⟩)
      exact single _ xM (List.mem_flatMap.mpr ⟨_,yBase,xy⟩)

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.PinMerge.PublicBulk
open Coins Nibble PinColor BulkPattern

variable {v g c K D b r : Nat} {α ρ δ e ε : Rat}
    {P : BulkPaint v g c} {S : AtomTemplate v g} {J : BulkMenu S P}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {A : PublicBulk P K D b r α ρ}

/-- The public window uses the same score and exact measured stock
on an operational menu admitted only on its positive words. -/
theorem transfer_local (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (registered : J.item∈A.jobs) (active : J.LocalAdmitted st σ) (ε0 : 0<ε)
    (room : bulkFenceMultiplier K (α^K) ε*
      (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v) :
    Box (J.stock st σ-1) (rowError K α ρ δ e+ε) ∧
      (J.rejects.length:Rat)*J.ideal.cap≤ε ∧
      ∀ C : BulkSlice J,(pins C.shape).length≤3→
        C.sampled st σ (rowError K α ρ δ e) ∧ C.uncut-C.ideal≤ε := by
  have prov : A.Active st σ J.provisional := ⟨registered,⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩⟩
  obtain ⟨_,loss,sl⟩ := A.transfer chosen e0 prov ε0 room
  refine ⟨J.stock_control_local st σ active (A.read_raw chosen e0 registered).1 loss,loss,?_⟩
  intro C few
  obtain ⟨s,h⟩ := sl C.preactivate few
  exact ⟨fun p => by simpa only [BulkSlice.preactivate_forecast] using s p,h⟩

end BHPT.AtomPrep.PinMerge.PublicBulk
