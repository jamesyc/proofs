module
public import BHPT.PathCaseRawThin
public import BHPT.AtomTwoReadFamilies

@[expose] public section

/-! Pull a real native keep-bank test back to the shared protected
tape, leaving the independent seat thinning coordinates unread.
The forecast, range-width, and weighted squared budget are the
original actual native ones, not a new arbitrary certificate. -/
namespace BHPT.PathCase.RawThin
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge

variable {v g : Nat}

def fromRaw : RawAddress v g→NativePort v g
  | .inl e => physicalPort e
  | .inr z => guestSlotPort z.1 z.2

@[simp] theorem literal_back (x : RawAddress v g) : literalPort (fromRaw x)=x := by
  cases x with
  | inl e => exact physical_port_literal e
  | inr z => exact guest_slot_literal z.1 z.2

@[simp] theorem back_literal (x : NativePort v g) : fromRaw (literalPort x)=x :=
  literal_port_inj (literal_back _)

def embed (x : NativePort v g) : Address v g := .inl (literalPort x)

theorem embed_inj {x y : NativePort v g} (e : embed x=embed y) : x=y :=
  literal_port_inj (Sum.inl.inj e)

def keepLaw (q ρ : Rat) : NativePort v g→Rat :=
  Sum.elim (fun _ => 1-q) (fun _ => 1-ρ)

@[simp] theorem keep_probability (q ρ : Rat) (s : Fin g→Rat) (x : NativePort v g) :
    probability q ρ s (embed x)=keepLaw q ρ x := by cases x <;> rfl

theorem keep_inventory :
    ((allNativePorts v g).map embed).Perm ((rawAddresses v g).map Sum.inl) := by
  have N := addresses_nodup (slotTable g v).length (Edge.complete v).length
  apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr (N.imp (fun h e => h (embed_inj e))))
      (List.pairwise_map.mpr ((TerminalMoments.allAddr_nd (Edge.graphComplete v) g).imp
        (fun h e => h (Sum.inl.inj e))))).mpr
  intro t
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨literalPort a,source_mem _,rfl⟩
  · intro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨fromRaw a,address_mem _,congrArg Sum.inl (literal_back a)⟩

private theorem mapped_expectation {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α→β) (inj : ∀ {a b},f a=f b → a=b) (p : β→Rat) (L : List α) (F : (α→Bool)→Rat) :
    expectation p (L.map f) (fun ω => F (ω ∘ f))=expectation (p ∘ f) L F := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih =>
    have eq (ω : β→Bool) (b : Bool) : (put ω (f a) b) ∘ f = put (ω ∘ f) a b := by
      funext x
      by_cases h : x=a
      · subst x; simp [Function.comp_def]
      · have z : f x≠f a := fun e => h (inj e)
        simp only [Function.comp_def,put_other _ h,put_other _ z]
    rw [List.map_cons,expectation,expectation]
    change ((1-p (f a))*expectation p (L.map f) (fun ω => F (put ω (f a) false ∘ f))+
      p (f a)*expectation p (L.map f) (fun ω => F (put ω (f a) true ∘ f))) = _
    simp only [eq,Function.comp_apply]
    rw [ih (fun w => F (put w a false)),ih (fun w => F (put w a true))]

theorem keep_expectation (q ρ : Rat) (s : Fin g→Rat) (F : (NativePort v g→Bool)→Rat) :
    expectation (probability q ρ s) (coordinates v g) (fun ω => F (realKeep ω)) =
      expectation (keepLaw q ρ) (allNativePorts v g) F := by
  let P : List (Address v g) := (rawAddresses v g).map Sum.inl
  let Z := (TerminalMoments.allSlots v g).map (Sum.inr : Fin g×Fin v→Address v g)
  let p : Address v g→Rat := probability q ρ s
  change expectation p (P++Z) (fun ω => F (realKeep ω))=_
  rw [expectation_overlay]
  have r (w z : Address v g→Bool) : realKeep (overlay P w z)=realKeep w := by
    funext a
    have e : embed a∈P := List.mem_map.mpr ⟨literalPort a,source_mem _,rfl⟩
    exact ite_eq_left e
  simp only [r,exp_const]
  have e := expectation_perm p (keep_inventory (v:=v) (g:=g)) 
    (List.pairwise_map.mpr ((addresses_nodup _ _).imp (fun h e => h (embed_inj e))))
    (fun ω => F (realKeep ω))
  rw [←e]
  have D : p ∘ embed = keepLaw q ρ := funext (keep_probability q ρ s)
  rw [show (fun ω => F (realKeep ω))=(fun ω => F (ω ∘ embed)) from rfl,
    mapped_expectation embed (fun h => embed_inj h),D]

private theorem full_outcome {α : Type} [DecidableEq α] (L : List α) (ω : α→Bool) :
    (fun a => if a∈L then ω a else false)∈outcomes L := by
  induction L with
  | nil =>
    have e : (fun a => if a∈([] : List α) then ω a else false)=(fun _ => false) := by
      funext a; simp
    rw [e]
    exact List.mem_singleton_self _
  | cons a L ih =>
    let z := fun x => if x∈L then ω x else false
    have e : (fun x => if x∈a::L then ω x else false)=put z a (ω a) := by
      funext x
      by_cases h : x=a
      · subst x; simp [put]
      · simp [put,h,z]
    rw [e]
    change put z a (ω a)∈(outcomes L).map (fun t => put t a false)++
      (outcomes L).map (fun t => put t a true)
    cases h : ω a
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨z,ih,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨z,ih,rfl⟩)

private theorem full_tape {α : Type} [DecidableEq α] (L : List α) (ω : α→Bool)
    (all : ∀ a,a∈L) : ω∈outcomes L := by
  have h := full_outcome L ω
  have e : (fun a => if a∈L then ω a else false)=ω := funext (fun a => ite_eq_left (all a))
  rwa [e] at h

theorem keep_outcome (ω : Address v g→Bool) : realKeep ω∈outcomes (allNativePorts v g) :=
  full_tape _ _ address_mem

def nativeWidth (W : List (RangedRead (NativePort v g))) : Address v g→Rat
  | .inl x => addressWidth W (fromRaw x)
  | .inr _ => 0

theorem native_width (W : List (RangedRead (NativePort v g))) (a : Address v g) :
    HasWidth (fun ω => scoreOf W (realKeep ω)) a (nativeWidth W a) := by
  intro ω
  cases a with
  | inr x =>
    have eq (b : Bool) : realKeep (put ω (.inr x) b)=realKeep ω := by
      funext y
      exact put_other b (by intro h; cases h)
    change scoreOf W (realKeep (put ω (.inr x) true))≤scoreOf W (realKeep (put ω (.inr x) false))+0 ∧
      scoreOf W (realKeep (put ω (.inr x) false))≤scoreOf W (realKeep (put ω (.inr x) true))+0
    rw [eq,eq,Rat.add_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  | inl x =>
    have eq (b : Bool) : realKeep (put ω (.inl x) b)=put (realKeep ω) (fromRaw x) b := by
      funext a
      by_cases h : a=fromRaw x
      · subst a
        simp [realKeep,put]
      · have ne : (Sum.inl (literalPort a) : Address v g)≠.inl x := by
          intro e
          apply h
          rw [←back_literal a,Sum.inl.inj e]
        change put ω (.inl x) b (.inl (literalPort a))=_
        rw [put_other b ne,put_other b h]
        rfl
    exact (show scoreOf W (realKeep (put ω (.inl x) true))≤
          scoreOf W (realKeep (put ω (.inl x) false))+addressWidth W (fromRaw x) ∧
        scoreOf W (realKeep (put ω (.inl x) false))≤
          scoreOf W (realKeep (put ω (.inl x) true))+addressWidth W (fromRaw x) from by
            rw [eq,eq]; exact read_score_spread W (fromRaw x) (realKeep ω))

theorem native_square (q ρ : Rat) (s : Fin g→Rat) (W : List (RangedRead (NativePort v g))) :
    ((coordinates v g).map (fun a => probability q ρ s a*nativeWidth W a*nativeWidth W a)).sum =
    ((allNativePorts v g).map (fun a => keepLaw q ρ a*addressWidth W a*addressWidth W a)).sum := by
  let f (a : Address v g) := probability q ρ s a*nativeWidth W a*nativeWidth W a
  change ((coordinates v g).map f).sum=_
  unfold coordinates
  rw [List.map_append,List.sum_append,←rat_sum_perm keep_inventory f,List.map_map,List.map_map]
  have clean : (f ∘ Sum.inr : Fin g×Fin v→Rat)=(fun _ => 0) := by
    funext a
    simp [f,nativeWidth,Rat.mul_zero]
  have expect : (f ∘ embed)=(fun a => keepLaw q ρ a*addressWidth W a*addressWidth W a) := by
    funext a
    simp only [Function.comp_apply,f,keep_probability]
    change keepLaw q ρ a*addressWidth W (fromRaw (literalPort a))*addressWidth W (fromRaw (literalPort a))=_
    rw [back_literal]
  rw [clean,rat_sum_const,Rat.mul_zero,Rat.add_zero,expect]

theorem verified_native (q ρ : Rat) (s : Fin g→Rat) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (hs : ∀ i,0≤s i ∧ s i≤ρ) (Q : Nat) (W : List (RangedRead (NativePort v g)))
    (h : VerifiedReadBudget (allNativePorts v g) W Q) :
    (∀ a,nativeWidth W a≤1/(Q:Rat)) ∧
    ((coordinates v g).map fun a => probability q ρ s a*nativeWidth W a*nativeWidth W a).sum≤1/(Q:Rat) := by
  obtain ⟨D,D0,each,maxD,eng⟩ := h
  refine ⟨?_,?_⟩
  · intro a
    cases a with
    | inl a => exact Rat.le_trans (each (fromRaw a)) maxD
    | inr a => exact Rat.le_trans D0 maxD
  · rw [native_square]
    apply Rat.le_trans _ eng
    exact raw_read_squared_credit (allNativePorts v g) (keepLaw q ρ) W D
      (fun a m => by rw [←keep_probability q ρ s a]; exact (law q ρ s hq ρ0 ρ1 hs _).2)
      (fun a _ => each a)

theorem choose_with_native {ι κ : Type} (N K : Nat) (A ε q ρ : Rat) (s : Fin g→Rat)
    (A0 : 0≤A) (A1 : 1≤A) (ε0 : 0<ε) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (hs : ∀ i,0≤s i ∧ s i≤ρ) (large : rawCutoff K ε A≤N)
    (L : List ι) (R : List κ) (many : L.length+R.length≤N^K)
    (rawTests : ι→List (TestTerm (RawAddress v g))) (nativeTests : κ→List (RangedRead (NativePort v g)))
    (rawWidth : ι→RawAddress v g→Rat)
    (raw_nd : ∀ t∈L,∀ u∈rawTests t,(u.bits.map Prod.fst).Nodup)
    (raw_width : ∀ t∈L,∀ a,0≤rawWidth t a ∧
      HasWidth (score (rawTests t)) a (rawWidth t a) ∧ rawWidth t a≤A/(N:Rat))
    (raw_square : ∀ t∈L,((coordinates v g).map fun a =>
      probability q ρ s a*rawWidth t (base a)*rawWidth t (base a)).sum≤A/(N:Rat))
    (native_budget : ∀ t∈R,VerifiedReadBudget (allNativePorts v g) (nativeTests t) N) :
    ∃ ω∈outcomes (coordinates v g),realKeep ω∈outcomes (allNativePorts v g) ∧
      (∀ t∈L,Box (score (rawTests t) (raw ω)-
        expectation (rawLaw q s) (rawAddresses v g) (score (rawTests t))) ε) ∧
      (∀ t∈R,Box (scoreOf (nativeTests t) (realKeep ω)-
        expectation (keepLaw q ρ) (allNativePorts v g) (scoreOf (nativeTests t))) ε) := by
  have N0 : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have s0 : 0≤(N:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr N0))
  have sc : 1/(N:Rat)≤A/(N:Rat) := Rat.mul_le_mul_of_nonneg_right A1 s0
  have bounds (t : κ) (m : t∈R) := verified_native q ρ s hq ρ0 ρ1 hs N (nativeTests t) (native_budget t m)
  obtain ⟨ω,ho,hRaw,hKeep⟩ := choose_with_aux N K A ε q ρ s A0 ε0 hq ρ0 ρ1 hs large L R many
    rawTests (fun t ω => scoreOf (nativeTests t) (realKeep ω)) rawWidth (fun t => nativeWidth (nativeTests t))
    raw_nd raw_width (fun t ht a _ => ⟨native_width _ _,Rat.le_trans ((bounds t ht).1 a) sc⟩) raw_square
    (fun t ht => Rat.le_trans (bounds t ht).2 sc)
  refine ⟨ω,ho,keep_outcome ω,fun t m => ⟨Rat.le_of_lt (hRaw t m).1,Rat.le_of_lt (hRaw t m).2⟩,?_⟩
  intro t ht
  have z := hKeep t ht
  rw [keep_expectation] at z
  exact ⟨Rat.le_of_lt z.1,Rat.le_of_lt z.2⟩

end BHPT.PathCase.RawThin
