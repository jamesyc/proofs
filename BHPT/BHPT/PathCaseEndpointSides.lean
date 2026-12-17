module
public import BHPT.PathCaseMatchingCatalogue

@[expose] public section

/-! Endpoint-side reads on exactly the same physical uniform
permutation as the Stage-C paired index counts. The donor lists
are frozen ordered original endpoints; repetitions are retained. -/
namespace BHPT.PathCase.Relabel
open AtomPrep.PinSample Coins Nibble BHPT.SmallCore
variable {α : Type} [DecidableEq α]

def sideSlot (s : Bool) (i : Nat) := 2*i + if s then 1 else 0

def onSide (b : Nat) (W : List α) (s : Bool) (x : α) : Bool :=
  (List.finRange b).any fun i => decide (W[sideSlot s i.val]?=some x)

def endpointBit (b : Nat) (W : List α) (s t : Bool) (e : α×α) : Bool :=
  onSide b W s e.1 && onSide b W t e.2

def endpointScore (b : Nat) (E : List (α×α)) (s t : Bool) (W : List α) : Rat :=
  (E.countP (endpointBit b W s t):Rat)

theorem side_permuted (b : Nat) (W : List α) (s : Bool) (x u v : α) :
    onSide b (W.map (exchange u v)) s x = onSide b W s (exchange u v x) := by
  unfold onSide
  apply congrArg (List.any (List.finRange b))
  funext i
  rw [List.getElem?_map]
  cases h : W[sideSlot s i.val]? with
  | none => simp
  | some y =>
    have e : exchange u v y=x ↔ y=exchange u v x :=
      ⟨fun h => (exchange_twice u v y).symm.trans (congrArg (exchange u v) h),
        fun h => (congrArg (exchange u v) h).trans (exchange_twice u v x)⟩
    simp [e]

theorem endpoint_width (A : List α) (b M : Nat) (E : List (α×α)) (s t : Bool)
    (cap : ∀ x∈A,E.countP (contains x)≤M) :
    Width A (2*b) (endpointScore b E s t) ((2*M:Nat):Rat) := by
  intro W _ _ _ u hu v hv
  let f := endpointBit b W s t
  have e : endpointScore b E s t (W.map (exchange u v)) =
      ((E.map (changedPair u v)).countP f:Rat) := by
    unfold endpointScore
    rw [List.countP_map]
    apply congrArg (fun F => ((E.countP F:Nat):Rat))
    funext x
    simp [f,endpointBit,changedPair,side_permuted]
  rw [e]
  have paid := paired_count_width E f u v
  have up := cap u hu
  have vp := cap v hv
  have h₁ : E.countP f≤(E.map (changedPair u v)).countP f+2*M := by omega
  have h₂ : (E.map (changedPair u v)).countP f≤E.countP f+2*M := by omega
  exact ⟨by simpa only [endpointScore,f,Rat.natCast_add] using Rat.natCast_le_natCast.mpr h₁,
    by simpa only [endpointScore,f,Rat.natCast_add] using Rat.natCast_le_natCast.mpr h₂⟩

private theorem side_indicator {b : Nat} {W : List α} (len : W.length=2*b) (nd : W.Nodup)
    (s : Bool) (x : α) :
    indicator (onSide b W s x) = ((List.finRange b).map fun i => atSlot x (sideSlot s i.val) W).sum := by
  let p := fun i : Fin b => decide (W[sideSlot s i.val]?=some x)
  unfold atSlot
  rw [show (fun i : Fin b => indicator (decide (W[sideSlot s i.val]?=some x))) =
    fun i => indicator (p i) from rfl,sum_events,List.countP_eq_length_filter]
  have cap : ((List.finRange b).filter p).length≤1 := by
    apply BHPT.TerminalMoments.singleton_count_by_unique _ (List.nodup_finRange _)
    intro i j _ _ hi hj
    have w₁ : sideSlot s i.val<W.length := by
      have e := i.isLt
      cases s <;> simp [sideSlot] <;> omega
    have w₂ : sideSlot s j.val<W.length := by
      have e := j.isLt
      cases s <;> simp [sideSlot] <;> omega
    have e : W[sideSlot s i.val]=W[sideSlot s j.val] := by
      have h₁ := of_decide_eq_true hi
      have h₂ := of_decide_eq_true hj
      simpa only [List.getElem?_eq_getElem w₁,List.getElem?_eq_getElem w₂,Option.some.injEq] using h₁.trans h₂.symm
    have d := nd.getElem_inj.mp e
    apply Fin.ext
    cases s <;> simp [sideSlot] at d <;> omega
  let S := (List.finRange b).filter p
  have on : onSide b W s x=true ↔ S≠[] := by
    change (List.finRange b).any p=true ↔ S≠[]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨i,hi,hp⟩
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hi,hp⟩ : i∈S)
    · intro h
      cases e : S with
      | nil => exact False.elim (h e)
      | cons i T =>
        have m : i∈S := by simp [e]
        exact ⟨i,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩
  have n : S.length≤1 := cap
  change indicator (onSide b W s x)=(S.length:Rat)
  cases e : onSide b W s x
  · have no : S=[] := Classical.byContradiction fun h => by have j := on.mpr h; simp [e] at j
    simp [no,indicator]
  · have ne := on.mp e
    have pos := List.length_pos_iff.mpr ne
    have one : S.length=1 := by omega
    simp [one,indicator]

private theorem joint_on_side {b : Nat} {W : List α} (len : W.length=2*b) (nd : W.Nodup)
    (s t : Bool) (x y : α) :
    indicator (endpointBit b W s t (x,y)) =
      ((List.finRange b).map fun i => ((List.finRange b).map fun j =>
        atSlot x (sideSlot s i.val) W * atSlot y (sideSlot t j.val) W).sum).sum := by
  have e : indicator (endpointBit b W s t (x,y)) =
      indicator (onSide b W s x)*indicator (onSide b W t y) := by
    unfold endpointBit
    cases onSide b W s x <;> cases onSide b W t y <;> simp [indicator]
  rw [e,side_indicator len nd s x,side_indicator len nd t y]
  rw [Rat.mul_comm]
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [Rat.mul_comm,←rat_sum_map_scale]

private theorem slot_pair_all_orders (A : List α) {n j k : Nat} (nd : A.Nodup)
    (fit : n≤A.length) (jl : j<n) (kl : k<n) {x y : α}
    (hx : x∈A) (hy : y∈A) (xy : x≠y) :
    takeMean A n (fun W => atSlot x j W*atSlot y k W) =
      if j=k then 0 else (A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹) := by
  by_cases e : j=k
  · subst k
    rw [ite_eq_left rfl,uniform_agreement A n nd fit (g := fun _ => 0) ?_,uniform_const]
    intro W _ _ _
    by_cases hit : W[j]?=some x
    · have no : W[j]?≠some y := fun h => xy (Option.some.inj (hit.symm.trans h))
      simp [atSlot,hit,xy,indicator]
    · simp [atSlot,hit,indicator]
  · rw [ite_eq_right e]
    rcases Nat.lt_or_gt_of_ne e with l|r
    · exact slots_uniform_pair A n j k nd fit l kl hx hy xy
    · have eq : (fun W => atSlot x j W*atSlot y k W) =
          fun W => atSlot y k W*atSlot x j W := funext fun _ => Rat.mul_comm ..
      rw [eq]
      exact slots_uniform_pair A n k j nd fit r jl hy hx (Ne.symm xy)

def sideWays (b : Nat) (s t : Bool) : Nat := b*(if s=t then b-1 else b)

private theorem side_ways_sum (b : Nat) (s t : Bool) (c : Rat) :
    (((List.finRange b).map fun i => ((List.finRange b).map fun j =>
      if sideSlot s i.val=sideSlot t j.val then 0 else c).sum).sum) =
      (sideWays b s t:Rat)*c := by
  have len (i : Fin b) :
      ((List.finRange b).map fun j => if sideSlot s i.val=sideSlot t j.val then 0 else c).sum =
        ((if s=t then b-1 else b:Nat):Rat)*c := by
    by_cases g : s=t
    · subst t
      rw [ite_eq_left rfl]
      have f (j : Fin b) : sideSlot s i.val=sideSlot s j.val ↔ j=i := by
        constructor
        · intro h; apply Fin.ext; cases s <;> simp [sideSlot] at h <;> omega
        · rintro rfl; rfl
      have e : (fun j : Fin b => if sideSlot s i.val=sideSlot s j.val then 0 else c) =
          fun j => if (decide (j≠i):Bool) then c else 0 := by
        funext j; by_cases eq:j=i <;> simp [f,eq]
      rw [e,←sum_filter_as_ite,rat_sum_const]
      let Z := List.finRange b
      have eq : (Z.filter (fun j => decide (j≠i))).Perm (Z.erase i) :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
          ((List.nodup_finRange _).erase _)).mpr (fun j => by
          by_cases e : j=i
          · subst j; simp [(List.nodup_finRange b).not_mem_erase]
          · simp [e,List.mem_erase_of_ne e])
      rw [eq.length_eq,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
    · rw [ite_eq_right g]
      have e (j : Fin b) : sideSlot s i.val≠sideSlot t j.val := by
        cases s <;> cases t <;> simp [sideSlot] at g ⊢ <;> omega
      rw [List.map_congr_left (fun j _ => ite_eq_right (e j)),rat_sum_const,List.length_finRange]
  rw [List.map_congr_left (fun i _ => len i),rat_sum_const,List.length_finRange,sideWays,Rat.natCast_mul,Rat.mul_assoc]

/-- The probability that two distinct original addresses are assigned
to prescribed sides of a uniform paired labelling. Their original
incidence or adjacency is irrelevant and never randomized. -/
theorem endpoint_event_mean (A : List α) (b : Nat) (nd : A.Nodup) (len : A.length=2*b)
    (s t : Bool) {x y : α} (hx : x∈A) (hy : y∈A) (xy : x≠y) :
    takeMean A (2*b) (fun W => indicator (endpointBit b W s t (x,y))) =
      (sideWays b s t:Rat)*((A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹)) := by
  rw [uniform_agreement A (2*b) nd (by omega) (fun _ h hd _ => joint_on_side h hd s t x y),
    uniform_sum]
  have slotFit (u : Bool) (i : Fin b) : sideSlot u i.val<2*b := by
    have h := i.isLt
    cases u <;> simp [sideSlot] <;> omega
  have mix (i : Fin b) :
      takeMean A (2*b) (fun W => ((List.finRange b).map (fun j =>
        atSlot x (sideSlot s i.val) W * atSlot y (sideSlot t j.val) W)).sum) =
      ((List.finRange b).map fun j => if sideSlot s i.val=sideSlot t j.val then 0 else
        (A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹)).sum := by
    rw [uniform_sum,List.map_congr_left fun j _ =>
      slot_pair_all_orders A nd (by omega) (slotFit s i) (slotFit t j) hx hy xy]
  rw [List.map_congr_left (fun i _ => mix i),side_ways_sum]

/-- Actual endpoint count over the original frozen ordered occurrences.
Their full-permutation mean is unaffected by repeated physical endpoints;
multiplicity is charged in the width, not in the expected probability. -/
theorem endpoint_score_mean (A : List α) (b : Nat) (nd : A.Nodup) (len : A.length=2*b)
    (s t : Bool) (E : List (α×α)) (active : ∀ e∈E,e.1∈A ∧ e.2∈A ∧ e.1≠e.2) :
    takeMean A (2*b) (endpointScore b E s t) =
      (E.length:Rat)*((sideWays b s t:Rat)*((A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹))) := by
  unfold endpointScore
  have e : (fun W => (E.countP (endpointBit b W s t):Rat)) =
      fun W => (E.map (fun a => indicator (endpointBit b W s t a))).sum :=
    funext fun W => (sum_events E (endpointBit b W s t)).symm
  rw [e]
  rw [uniform_sum]
  have per (e : α×α) (m : e∈E) :
      takeMean A (2*b) (fun W => indicator (endpointBit b W s t e)) =
        (sideWays b s t:Rat)*((A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹)) := by
    obtain ⟨x,y⟩ := e
    have h := active (x,y) m
    exact endpoint_event_mean A b nd len s t h.1 h.2.1 h.2.2
  rw [List.map_congr_left per,rat_sum_const]

end BHPT.PathCase.Relabel
