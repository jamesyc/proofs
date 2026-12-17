module
public import BHPT.PathCaseUnifiedRaw
public import BHPT.CoinDisjointReads
public import BHPT.AtomNativeTemplateTags
public import BHPT.AtomColorComposed
public import BHPT.PathCaseWeightedSplit

@[expose] public section

/-! Raw physical protection and raw guest masks on the same outer
tape as the accepted ordinary ports. The second tape is independent.
A true raw slot is a protected slot, never a new assumption.
Distinct source addresses have disjoint actual reads. -/
namespace BHPT.PathCase.RawThin
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments BHPT.AtomPrep.PinMerge

variable {v g : Nat}
abbrev Address (v g : Nat) := RawAddress v g ⊕ (Fin g×Fin v)

def coordinates (v g : Nat) : List (Address v g) :=
  (rawAddresses v g).map Sum.inl ++
  ((allSlots v g).map Sum.inr)

theorem source_mem (a : RawAddress v g) : a∈rawAddresses v g := by
  cases a with
  | inl e => exact allAddr_edge (Edge.mem_complete e)
  | inr a => exact allAddr_slot _ a

@[simp] theorem member (a : Address v g) : a∈coordinates v g := by
  cases a with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,source_mem a,rfl⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,mem_allSlots x,rfl⟩)

theorem distinct : (coordinates v g).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr ((allAddr_nd (Edge.graphComplete v) g).imp
    (fun ne h => ne (Sum.inl.inj h))),List.pairwise_map.mpr ((allSlots_nd v g).imp
    (fun ne h => ne (Sum.inr.inj h))),?_⟩
  intro a ha b hb h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  cases h

def probability (q ρ : Rat) (s : Fin g→Rat) : Address v g→Rat
  | .inl (.inl _) => 1-q
  | .inl (.inr _) => 1-ρ
  | .inr z => s z.1/ρ

theorem law (q ρ : Rat) (s : Fin g→Rat) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (hs : ∀ i,0≤s i ∧ s i≤ρ) (x : Address v g) :
    0≤probability q ρ s x ∧ probability q ρ s x≤1 := by
  cases x with
  | inl x => cases x <;> simp only [probability] <;> grind
  | inr a =>
    simp only [probability]
    refine ⟨Rat.mul_nonneg (hs a.1).1 (Rat.le_of_lt (Rat.inv_pos.mpr ρ0)),?_⟩
    apply Rat.le_of_mul_le_mul_right _ ρ0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ρ0),Rat.one_mul]
    exact (hs a.1).2

def raw (ω : Address v g→Bool) : RawAddress v g→Bool
  | .inl e => !(ω (.inl (.inl e)))
  | .inr z => !(ω (.inl (.inr z))) && ω (.inr z)

def realKeep (ω : Address v g→Bool) (u : AtomPrep.PinMerge.NativePort v g) : Bool :=
  ω (.inl (AtomPrep.PinMerge.literalPort u))

theorem physical_real (ω : Address v g→Bool) (e : Edge v) :
    raw ω (.inl e)= !(realKeep ω (AtomPrep.PinMerge.physicalPort e)) := by
  rw [realKeep,AtomPrep.PinMerge.physical_port_literal]
  rfl

theorem slot_real (ω : Address v g→Bool) (i : Fin g) (x : Fin v) :
    rawAllowed (raw ω) i x=true → realKeep ω (AtomPrep.PinMerge.guestSlotPort i x)=false := by
  simp only [rawAllowed,raw,Bool.and_eq_true_iff,Bool.not_eq_true']
  intro h
  rw [realKeep,AtomPrep.PinMerge.guest_slot_literal]
  exact h.1

def base : Address v g→RawAddress v g
  | .inl z => z
  | .inr z => .inr z

def fibers : RawAddress v g→List (Address v g)
  | .inl e => [.inl (.inl e)]
  | .inr z => [.inl (.inr z),.inr z]

theorem fiber_of_member {x : Address v g} {z : RawAddress v g} :
    x∈fibers z ↔ base x=z := by
  cases x with
  | inl x => cases x <;> cases z <;> simp [fibers,base,eq_comm]
  | inr x => cases z <;> simp [fibers,base,eq_comm]

theorem read_fiber {z : RawAddress v g} {ω φ : Address v g→Bool}
    (equal : ∀ x∈fibers z,ω x=φ x) : raw ω z=raw φ z := by
  cases z with
  | inl e =>
    change (!(ω (.inl (.inl e)))) = (!(φ (.inl (.inl e))))
    rw [equal _ (by simp [fibers])]
  | inr x =>
    change (!(ω (.inl (.inr x))) && ω (.inr x))=(!(φ (.inl (.inr x))) && φ (.inr x))
    rw [equal _ (by simp [fibers]),equal (.inr x) (by simp [fibers])]

theorem physical_mean (q ρ : Rat) (s : Fin g→Rat) (e : Edge v) :
    expectation (probability q ρ s) (coordinates v g) (fun ω => indicator (raw ω (.inl e)))=q := by
  simp only [raw,indicator_complement,expectation_sub,exp_const,
    coin_address_mean _ _ distinct _ (member _),probability]
  grind

theorem slot_mean (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ) (a : Fin g×Fin v) :
    expectation (probability q ρ s) (coordinates v g) (fun ω => indicator (raw ω (.inr a)))=s a.1 := by
  have rwflag : (fun ω : Address v g→Bool => indicator (raw ω (.inr a))) =
      (fun ω => indicator (!(ω (.inl (.inr a)))) * indicator (ω (.inr a))) := by
    funext ω
    cases h : ω (.inl (.inr a)) <;> cases k : ω (.inr a) <;>
      simp [raw,indicator,h,k]
  rw [rwflag]
  change expectation (probability q ρ s) (coordinates v g)
    (fun ω => indicator (!(ω (.inl (.inr a)))) * indicator (ω (.inr a)))=s a.1
  rw [disjoint_reads_product _ _ [.inl (.inr a)] [.inr a] distinct (fun x _ => member x)
    (by simp) _ _ ?_ ?_]
  · simp only [indicator_complement,expectation_sub,exp_const,
      coin_address_mean _ _ distinct _ (member _),probability]
    rw [show (1:Rat)-(1-ρ)=ρ by grind,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt ρ0)]
  · intro ω φ e
    exact congrArg (fun b => indicator (!b)) (e (.inl (.inr a)) (by simp))
  · intro ω φ e
    exact congrArg indicator (e (.inr a) (by simp))

theorem flag_mean (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (z : RawAddress v g) (b : Bool) :
    expectation (probability q ρ s) (coordinates v g) (fun ω => indicator (validBit (some b) (raw ω z))) =
      prescribedWeight (rawLaw q s z) (some b) := by
  have T : expectation (probability q ρ s) (coordinates v g)
      (fun ω => indicator (raw ω z))=rawLaw q s z := by
    cases z with
    | inl e => exact physical_mean q ρ s e
    | inr a => exact slot_mean q ρ s ρ0 a
  cases b
  · have e (ω : Address v g→Bool) : validBit (some false) (raw ω z)= !(raw ω z) := by
      cases raw ω z <;> decide
    simp only [e,indicator_complement,expectation_sub,exp_const,T,prescribedWeight]
  · have e (ω : Address v g→Bool) : validBit (some true) (raw ω z)=raw ω z := by
      cases raw ω z <;> decide
    simp only [e,T,prescribedWeight]

private theorem takes_reads (L : List (RawAddress v g×Bool)) :
    Reads (L.flatMap fun p => fibers p.1) (fun ω => indicator (takes L (raw ω))) := by
  intro ω φ same
  apply congrArg indicator
  apply Bool.eq_iff_iff.mpr
  simp only [takes,List.all_eq_true]
  have c (a : RawAddress v g×Bool) (m : a∈L) : raw ω a.1=raw φ a.1 := by
    apply read_fiber
    intro x hx
    exact same x (List.mem_flatMap.mpr ⟨a,m,hx⟩)
  constructor <;> intro h a m
  · rw [←c a m]
    exact h a m
  · rw [c a m]
    exact h a m

theorem joint (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (W : List (RawAddress v g×Bool)) (nd : (W.map Prod.fst).Nodup) :
    expectation (probability q ρ s) (coordinates v g) (fun ω => indicator (takes W (raw ω))) =
      (W.map fun u => prescribedWeight (rawLaw q s u.1) (some u.2)).prod := by
  induction W with
  | nil => simp only [takes,List.all_nil,indicator,ite_true,exp_const,List.map_nil,List.prod_nil]
  | cons a W ih =>
    have n := List.nodup_cons.mp nd
    have eq (ω : Address v g→Bool) :
        indicator (takes (a::W) (raw ω)) =
          indicator (validBit (some a.2) (raw ω a.1))*indicator (takes W (raw ω)) := by
      change indicator (validBit (some a.2) (raw ω a.1) && takes W (raw ω))=_
      cases validBit (some a.2) (raw ω a.1) <;> cases takes W (raw ω) <;> simp [indicator]
    simp only [eq,List.map_cons,List.prod_cons]
    rw [disjoint_reads_product _ _ (fibers a.1) (W.flatMap fun p => fibers p.1)
      distinct (fun x _ => member x) ?_ _ _ ?_ (takes_reads W),flag_mean _ _ _ ρ0,ih n.2]
    · intro x he hx
      obtain ⟨b,bm,hm⟩ := List.mem_flatMap.mp he
      have q := (fiber_of_member.mp hm).symm.trans (fiber_of_member.mp hx)
      exact n.1 (List.mem_map.mpr ⟨b,bm,q⟩)
    · intro ω φ e
      exact congrArg (fun t => indicator (validBit (some a.2) t)) (read_fiber e)

theorem score_mean (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (T : List (TestTerm (RawAddress v g))) (nd : ∀ t∈T,(t.bits.map Prod.fst).Nodup) :
    expectation (probability q ρ s) (coordinates v g) (fun ω => score T (raw ω)) =
      expectation (rawLaw q s) (rawAddresses v g) (score T) := by
  have e : (fun ω : Address v g→Bool => score T (raw ω)) =
      (fun ω => (T.map fun t => t.score (raw ω)).sum) := rfl
  rw [e,expectation_sum]
  change _ = expectation (rawLaw q s) (rawAddresses v g) (fun ω => (T.map fun t => t.score ω).sum)
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t m
  change expectation _ _ (fun ω => t.weight*indicator (takes t.bits (raw ω))) =
    expectation _ _ (fun ω => t.weight*indicator (takes t.bits ω))
  simp only [exp_scale]
  rw [joint _ _ _ ρ0 _ (nd t m)]
  apply congrArg (t.weight*·)
  exact (joint_event _ (rawAddresses v g) _ (allAddr_nd _ _) (nd t m)
    (fun a _ => source_mem a)).symm

/-- A single coordinate of this larger tape can affect only its one
literal raw address, even across different prelisted tests. -/
theorem outside (ω : Address v g→Bool) (x : Address v g) (b : Bool) {z : RawAddress v g}
    (h : z≠base x) : raw (put ω x b) z=raw ω z := by
  apply read_fiber
  intro a m
  exact put_other b (fun eq => h ((fiber_of_member.mp m).symm.trans (congrArg base eq)))

theorem inherits_width (F : (RawAddress v g→Bool)→Rat) (x : Address v g) (d : Rat)
    (d0 : 0≤d) (w : HasWidth F (base x) d) :
    HasWidth (fun ω => F (raw ω)) x d := by
  intro ω
  let ψ := raw ω
  let c (b : Bool) := raw (put ω x b) (base x)
  have e (b : Bool) : raw (put ω x b)=put ψ (base x) (c b) := by
    funext a
    by_cases h : a=base x
    · subst a
      simp [c,put]
    · rw [put_other _ h]
      exact outside ω x b h
  change F (raw (put ω x true))≤F (raw (put ω x false))+d ∧
    F (raw (put ω x false))≤F (raw (put ω x true))+d
  rw [e true,e false]
  have k := w ψ
  cases c true <;> cases c false <;> grind


theorem width_total (T : List (TestTerm (RawAddress v g))) (r : Nat)
    (rank : ∀ t∈T,t.bits.length≤r) :
    ((coordinates v g).map (fun x => sensitivity T (base x))).sum ≤
      2*(r:Rat)*(T.map TestTerm.weight).sum := by
  let f := sensitivity T
  have whole := WeightedSplit.sensitivity_total (rawAddresses v g) (allAddr_nd _ _) T r rank
  have nonneg (a) := WeightedSplit.sensitivity_nonneg T a
  have a0 : (((Edge.graphComplete v).edges.map fun e => f (.inl e)).sum:Rat)≥0 := by
    induction (Edge.graphComplete v).edges with
    | nil => exact Rat.le_refl
    | cons e L ih => exact Rat.add_nonneg (nonneg _) ih
  have sub : (((allSlots v g).map fun x => f (.inr x)).sum:Rat)≤
      ((rawAddresses v g).map f).sum := by
    unfold rawAddresses allAddresses
    rw [List.map_append,List.sum_append,List.map_map,List.map_map]
    change (((allSlots v g).map fun x => f (.inr x)).sum:Rat)≤
      ((Edge.graphComplete v).edges.map fun e => f (.inl e)).sum+
      ((allSlots v g).map fun x => f (.inr x)).sum
    have d := (Rat.add_le_add_right (c := ((allSlots v g).map fun x => f (.inr x)).sum)).mpr a0
    simpa only [Rat.zero_add] using d
  unfold coordinates
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,base]
  have en := rat_add_le whole (Rat.le_trans sub whole)
  change ((rawAddresses v g).map f).sum+((allSlots v g).map (fun z => f (.inr z))).sum≤_
  grind

/-- Simultaneous actual raw mixed tests on the shared protected tape. -/
theorem choose_on_tape {ι : Type} (N K r : Nat) (C M ε q ρ : Rat)
    (s : Fin g→Rat) (C0 : 0≤C) (M0 : 0≤M) (ε0 : 0<ε)
    (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ) (ρ1 : ρ≤1) (hs : ∀ i,0≤s i ∧ s i≤ρ)
    (big : rawCutoff K ε (WeightedSplit.exposure C M (2*r))≤N)
    (U : List ι) (T : ι→List (TestTerm (RawAddress v g))) (many : U.length≤N^K)
    (rank : ∀ t∈U,∀ w∈T t,w.bits.length≤r)
    (total : ∀ t∈U,((T t).map TestTerm.weight).sum≤M)
    (point : ∀ t∈U,∀ a,sensitivity (T t) a≤C/(N:Rat))
    (nd : ∀ t∈U,∀ u∈T t,(u.bits.map Prod.fst).Nodup) :
    ∃ ω∈outcomes (coordinates v g),∀ t∈U,
      -ε<score (T t) (raw ω)-expectation (rawLaw q s) (rawAddresses v g) (score (T t)) ∧
      score (T t) (raw ω)-expectation (rawLaw q s) (rawAddresses v g) (score (T t))<ε := by
  let A := WeightedSplit.exposure C M (2*r)
  let p : Address v g→Rat := probability q ρ s
  have r0 : 0≤(r:Rat) := Rat.natCast_nonneg
  have h0 : 0≤C*((2*r:Nat):Rat)*M := Rat.mul_nonneg (Rat.mul_nonneg C0 Rat.natCast_nonneg) M0
  have A0 : 0≤A := by dsimp [A,WeightedSplit.exposure]; grind
  have n : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big
  have iv : 0≤(N:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n))
  have c : C≤A := by dsimp [A,WeightedSplit.exposure]; grind
  have ca : C/(N:Rat)≤A/(N:Rat) := Rat.mul_le_mul_of_nonneg_right c iv
  have Cn : 0≤C/(N:Rat) := Rat.mul_nonneg C0 iv
  obtain ⟨ω,hw,ok⟩ := chooseRawExplicit K A ε A0 ε0 N big (coordinates v g) p U
    (fun t ω => score (T t) (raw ω)) (fun t a => sensitivity (T t) (base a))
    distinct (fun a _ => law q ρ s hq ρ0 ρ1 hs a) many
    (fun t ht a _ => ⟨inherits_width _ _ _ (WeightedSplit.sensitivity_nonneg _ _) (score_has_width _ _),
      Rat.le_trans (point t ht _) ca⟩) (by
        intro t ht
        let d (x : Address v g) := sensitivity (T t) (base x)
        have e := rat_sum_map_le (coordinates v g) (fun a => p a*d a*d a) (fun a => C/(N:Rat)*d a) (by
          intro a _
          have m := Rat.mul_le_mul_of_nonneg_right (law q ρ s hq ρ0 ρ1 hs a).2
            (WeightedSplit.sensitivity_nonneg (T t) (base a))
          change p a*d a≤_ at m
          rw [Rat.one_mul] at m
          exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans m (point t ht _))
            (WeightedSplit.sensitivity_nonneg (T t) (base a)))
        rw [rat_sum_map_scale] at e
        have all := Rat.le_trans (width_total (T t) r (rank t ht))
          (Rat.mul_le_mul_of_nonneg_left (total t ht) (Rat.mul_nonneg (by decide) r0))
        have pass := Rat.le_trans e (Rat.mul_le_mul_of_nonneg_left all Cn)
        refine Rat.le_trans pass ?_
        simp only [A,WeightedSplit.exposure,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.add_mul]
        have f := Rat.mul_nonneg (Rat.add_nonneg (by decide : (0:Rat)≤1) C0) iv
        grind)
  exact ⟨ω,hw,fun t ht => by simpa only [p,score_mean q ρ s ρ0 _ (nd t ht)] using ok t ht⟩


/-- Additional broader protection observables are included in the same
union bound, provided their complete dependence on the tape has been
priced. This is the supported way to retain an earlier prelisted
broad prediction while choosing the raw slot thinnings. -/
theorem choose_with_aux {ι κ : Type} (N K : Nat) (A ε q ρ : Rat) (s : Fin g→Rat)
    (A0 : 0≤A) (ε0 : 0<ε) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (hs : ∀ i,0≤s i ∧ s i≤ρ) (large : rawCutoff K ε A≤N)
    (L : List ι) (R : List κ) (many : L.length+R.length≤N^K)
    (rawTests : ι→List (TestTerm (RawAddress v g)))
    (auxTests : κ→(Address v g→Bool)→Rat)
    (rawWidth : ι→RawAddress v g→Rat) (auxWidth : κ→Address v g→Rat)
    (raw_nd : ∀ t∈L,∀ u∈rawTests t,(u.bits.map Prod.fst).Nodup)
    (raw_width : ∀ t∈L,∀ a,0≤rawWidth t a ∧
      HasWidth (score (rawTests t)) a (rawWidth t a) ∧ rawWidth t a≤A/(N:Rat))
    (aux_width : ∀ t∈R,∀ a∈coordinates v g,
      HasWidth (auxTests t) a (auxWidth t a) ∧ auxWidth t a≤A/(N:Rat))
    (raw_square : ∀ t∈L,((coordinates v g).map fun a =>
      probability q ρ s a*rawWidth t (base a)*rawWidth t (base a)).sum≤A/(N:Rat))
    (aux_square : ∀ t∈R,((coordinates v g).map fun a =>
      probability q ρ s a*auxWidth t a*auxWidth t a).sum≤A/(N:Rat)) :
    ∃ ω∈outcomes (coordinates v g),
      (∀ t∈L,
        -ε<score (rawTests t) (raw ω)-expectation (rawLaw q s) (rawAddresses v g) (score (rawTests t)) ∧
        score (rawTests t) (raw ω)-expectation (rawLaw q s) (rawAddresses v g) (score (rawTests t))<ε) ∧
      (∀ t∈R,
        -ε<auxTests t ω-expectation (probability q ρ s) (coordinates v g) (auxTests t) ∧
        auxTests t ω-expectation (probability q ρ s) (coordinates v g) (auxTests t)<ε) := by
  let T := L.map Sum.inl ++ R.map Sum.inr
  let f (t : ι⊕κ) : (Address v g→Bool)→Rat := Sum.elim
    (fun a ω => score (rawTests a) (raw ω)) auxTests t
  let d (t : ι⊕κ) : Address v g→Rat := Sum.elim
    (fun a b => rawWidth a (base b)) auxWidth t
  have lh (t : ι) : Sum.inl t∈T ↔ t∈L := by simp [T]
  have rh (t : κ) : Sum.inr t∈T ↔ t∈R := by simp [T]
  obtain ⟨ω,ho,meas⟩ := chooseRawExplicit K A ε A0 ε0 N large (coordinates v g)
    (probability q ρ s) T f d distinct (fun x _ => law q ρ s hq ρ0 ρ1 hs x)
    (by simpa only [T,List.length_append,List.length_map] using many) (by
      intro t h a m
      cases t with
      | inl t =>
        have e := raw_width t ((lh t).mp h) (base a)
        exact ⟨inherits_width _ _ _ e.1 e.2.1,e.2.2⟩
      | inr t => exact aux_width t ((rh t).mp h) a m) (by
      intro t h
      cases t with
      | inl t => exact raw_square t ((lh t).mp h)
      | inr t => exact aux_square t ((rh t).mp h))
  refine ⟨ω,ho,?_,?_⟩
  · intro t m
    simpa only [f,Sum.elim_inl,score_mean _ _ _ ρ0 _ (raw_nd t m)] using meas (.inl t) ((lh t).mpr m)
  · intro t m
    exact meas (.inr t) ((rh t).mpr m)


theorem unified_bits_nd (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (t : UnifiedRaw v g) (a : TestTerm (RawAddress v g)) (m : a∈UnifiedRaw.rows L excluded t) :
    (a.bits.map Prod.fst).Nodup := by
  cases t with
  | incoming x =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact ParityRaw.bits_nd _ _ _
  | read t =>
    cases t with
    | neighbors C =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact C.bits_distinct j
    | column C =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact C.bits_nd j

def unifiedCutoff (K k b : Nat) (ε : Rat) : Nat :=
  max 16 (2^(4*rawCutoff (8*K) ε (WeightedSplit.exposure 1 (b:Rat) (2*k))))

theorem choose_unified (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (K k b B : Nat) (k2 : 2≤k) (b0 : 0<b) (B0 : 0<B)
    (ε q ρ : Rat) (s : Fin g→Rat) (ε0 : 0<ε) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ)
    (ρ1 : ρ≤1) (hs : ∀ i,0≤s i ∧ s i≤ρ)
    (Q : List (RawQuery v g)) (sizes : Q.length+v≤v^K)
    (ranks : ∀ t∈Q,t.rank≤k) (count : L.count≤b*v) (guests : g≤b*v)
    (P : ∀ x,L.parentCount x≤B) (G : ∀ i,L.guestCount i≤B)
    (read : B≤(sampleScale v)^2) (big : unifiedCutoff K k b ε≤v) :
    ∃ ω∈outcomes (coordinates v g),
      (∀ t∈Q,ParityOrientation.Close ε ((t.actual (raw ω):Rat)*(v:Rat)⁻¹-t.forecast q s)) ∧
      ∀ x, ParityOrientation.Close ε (((ParityRaw.hits L excluded (raw ω) x).length:Rat)*(v:Rat)⁻¹-
        ParityRaw.forecast L excluded q s x) := by
  let U := sampleScale v
  let bnd := WeightedSplit.exposure 1 (b:Rat) (2*k)
  let D := rawCutoff (8*K) ε bnd
  let T := UnifiedRaw.prelist Q
  let W := UnifiedRaw.rows L excluded
  obtain ⟨h16,hcut⟩ := Nat.max_le.mp big
  have v0 : 0<v := by omega
  have u0 : 0<U := sample_scale_pos _
  have du : D≤U := by
    change 2^(4*D)≤v at hcut
    have e := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr hcut
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=D)))
      (Nat.pow_le_pow_right (by decide : 0<2) (show D≤v.log2/4 by omega))
  have stock : T.length≤U^(8*K) := by
    apply sample_scale_test_count v T.length K h16
    simpa only [T,UnifiedRaw.prelist,List.length_append,List.length_map,List.length_finRange] using sizes
  have widths : U^2*U≤v := by
    rw [←Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_right u0 (by decide : 3≤4)) (sample_scale_fourth v v0)
  have vk : (v:Rat)*(v:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have vInv0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have uk : (U:Rat)*(U:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr u0))
  have uInv0 : 0≤(U:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr u0))
  have rho : (B:Rat)*(v:Rat)⁻¹≤(U:Rat)⁻¹ := by
    have H := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.mul_le_mul_right U read) widths)
    rw [Rat.natCast_mul] at H
    have y := Rat.mul_le_mul_of_nonneg_right H (Rat.mul_nonneg vInv0 uInv0)
    have e : (B:Rat)*(U:Rat)*((v:Rat)⁻¹*(U:Rat)⁻¹)=(B:Rat)*(v:Rat)⁻¹ := by
      calc
        _ = (B:Rat)*(v:Rat)⁻¹*((U:Rat)*(U:Rat)⁻¹) := by grind
        _ = _ := by rw [uk,Rat.mul_one]
    rw [e,←Rat.mul_assoc,vk,Rat.one_mul] at y
    exact y
  have wt (t : UnifiedRaw v g) (ht : t∈T) (a : TestTerm (RawAddress v g)) (ha : a∈W t) :=
    UnifiedRaw.rows_quality L excluded k k2 t (fun w h => ranks w
      ((UnifiedRaw.read_mem Q w).mp (h ▸ ht))) a ha
  obtain ⟨ω,ho,meas⟩ := choose_on_tape U (8*K) k 1 (b:Rat) ε q ρ s
    (by decide) Rat.natCast_nonneg ε0 hq ρ0 ρ1 hs du T W stock
    (fun t ht a ha => (wt t ht a ha).2)
    (by
      intro t ht
      have e := rat_sum_map_le (W t) TestTerm.weight (fun _ => (v:Rat)⁻¹)
        (fun a ha => by simpa only [Rat.div_def,Rat.one_mul] using (wt t ht a ha).1)
      rw [rat_sum_const] at e
      apply Rat.le_trans e
      have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
        (UnifiedRaw.rows_le L excluded b guests count b0 t)) vInv0
      rw [Rat.natCast_mul,Rat.mul_assoc,vk,Rat.mul_one] at h
      exact h)
    (by
      intro t ht a
      have e := sensitivity_cardinal (W t) a vInv0 (fun w hw => by
        simpa only [Rat.div_def,Rat.one_mul] using (wt t ht w hw).1)
        (UnifiedRaw.rows_read L excluded B B0 P G t a)
      exact Rat.le_trans e (by simpa only [Rat.div_def,Rat.one_mul] using rho))
    (fun t _ a h => unified_bits_nd L excluded t a h)
  refine ⟨ω,ho,?_,?_⟩
  · intro t ht
    simpa only [W,UnifiedRaw.actual_eq,UnifiedRaw.prediction_eq,UnifiedRaw.count,UnifiedRaw.prediction,
      ParityOrientation.Close] using meas (.read t) ((UnifiedRaw.read_mem Q t).mpr ht)
  · intro x
    simpa only [W,UnifiedRaw.actual_eq,UnifiedRaw.prediction_eq,UnifiedRaw.count,UnifiedRaw.prediction,
      ParityOrientation.Close] using meas (.incoming x) (UnifiedRaw.incoming_mem Q x)

end BHPT.PathCase.RawThin
