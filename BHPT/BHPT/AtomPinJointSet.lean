module
public import BHPT.AtomPinJointChoose

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies

open Coins Nibble PinColor
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

theorem fibre_tip_count (h : {h // h∈H}) (x : Fin v) :
    (B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip=x))=
      if (B.fibre h).bank.any (fun k => decide ((B.copyName k).tip=x)) then 1 else 0 := by
  let S := (B.fibre h).bank
  let p (k : B.Copy) := decide ((B.copyName k).tip=x)
  let L := S.filter p
  have nd : L.Nodup := (B.fibre h).distinct.filter p
  change S.countP p=(if S.any p then 1 else 0)
  rw [List.countP_eq_length_filter]
  change L.length=_
  cases ls : L with
  | nil =>
    have no : S.any p=false := by
      cases b : S.any p
      · rfl
      · obtain ⟨k,m,pass⟩ := List.any_eq_true.mp b
        have e : k∈L := List.mem_filter.mpr ⟨m,pass⟩
        simp [ls] at e
    simp [no]
  | cons k R =>
    have mk : k∈L := by rw [ls]; exact List.mem_cons_self
    obtain ⟨sk,pk⟩ := List.mem_filter.mp mk
    have live : S.any p=true := List.any_eq_true.mpr ⟨k,sk,pk⟩
    have e : R=[] := by
      by_cases b : R=[]
      · exact b
      · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil R b
        have ml : l∈L := by rw [ls]; exact List.mem_cons_of_mem _ hl
        obtain ⟨sl,pl⟩ := List.mem_filter.mp ml
        have h₁ : (B.copyName k).tip=x := of_decide_eq_true pk
        have h₂ : (B.copyName l).tip=x := of_decide_eq_true pl
        have eq := B.fibre_tip_unique h sk sl (h₁.trans h₂.symm)
        rw [ls] at nd
        exact False.elim ((List.nodup_cons.mp nd).1 (eq.symm ▸ hl))
    simp [e,live]

theorem fixed_drift_indicator (w : SourceWeights H) (x : Fin v) :
    B.fixedDrift w x=
      (H.attach.map (fun h => (Series (w h):Rat)*
        indicator ((B.fibre h).bank.any (fun k => decide ((B.copyName k).tip=x)))*
        ((B.fibre h).bank.length:Rat)⁻¹)).sum := by
  unfold fixedDrift
  congr 1
  apply List.map_congr_left
  intro h _
  rw [B.fibre_tip_count]
  cases u : (B.fibre h).bank.any (fun k => decide ((B.copyName k).tip=x)) <;> simp [indicator]

/-- Bounded nonnegative, per-tip observations on the genuine ordered
pins. The output is an integer, so the rational tail can be used at
a fully explicit cutoff. For an allowed set, take value 0/1. -/
def fixedSetValue (Y : List (Fin v)) (p : PinName v g) : Nat :=
  if p.tip∈Y then 1 else 0

noncomputable def weightedValue (h : {h // h∈H}) (w : Fin h.val.pins→Nat)
    (value : PinName v g→Nat) (L : List B.Copy) : Nat :=
  Series fun j => w j*((L[j.val]?).elim 0 (fun k => value (B.copyName k)))

theorem weighted_value_width (h : {h // h∈H}) (w : Fin h.val.pins→Nat)
    (value : PinName v g→Nat) (b : Nat) (L : List B.Copy)
    (cap : ∀ k,value (B.copyName k)≤b) :
    B.weightedValue h w value L≤b*Series w := by
  unfold weightedValue
  rw [Orientation.series_map,Orientation.series_map]
  have lift (T : List (Fin h.val.pins)) :
      b*(T.map w).sum=(T.map (fun j => b*w j)).sum := by
    induction T with
    | nil => simp
    | cons j T ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [lift]
  apply DegreeLedger.sum_map_le
  intro j _
  have bound : (L[j.val]?).elim 0 (fun k => value (B.copyName k))≤b := by
    cases a : L[j.val]?
    · simp
    · next k => simpa only [a,Option.elim_some] using cap k
  exact Nat.le_trans (Nat.mul_le_mul_left (w j) bound) (Nat.le_of_eq (Nat.mul_comm _ _))

theorem weighted_value_mean (h : {h // h∈H}) (w : Fin h.val.pins→Nat)
    (value : PinName v g→Nat) :
    PinSample.takeMean (B.fibre h).bank h.val.pins
      (fun L => (B.weightedValue h w value L:Rat))=
      (Series w:Rat)*(((B.fibre h).bank.map (fun k => (value (B.copyName k):Rat))).sum)*
        ((B.fibre h).bank.length:Rat)⁻¹ := by
  let S := (B.fibre h).bank
  let f := fun k => (value (B.copyName k):Rat)
  have valueAt (L : List B.Copy) : (B.weightedValue h w value L:Rat)=
      ((List.finRange h.val.pins).map (fun j => (w j:Rat)*PinSample.valueAt j.val f L)).sum := by
    rw [weightedValue,Orientation.series_map,cast_sum_nat,List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    unfold PinSample.valueAt
    cases q : L[j.val]? <;> simp [q,f]
  have step (j : Fin h.val.pins) :
      PinSample.takeMean S h.val.pins (fun L => (w j:Rat)*PinSample.valueAt j.val f L)=
        (((S.map f).sum)*((S.length:Rat)⁻¹))*(w j:Rat) := by
    have fits : h.val.pins≤S.length := (B.fibre h).enough
    rw [PinSample.uniform_scale,PinSample.uniform_slot_observable S h.val.pins j.val
      (B.fibre h).distinct fits j.isLt f,Rat.mul_comm]
  simp only [valueAt]
  rw [PinSample.uniform_sum]
  change ((List.finRange h.val.pins).map (fun j => PinSample.takeMean S h.val.pins
    (fun L => (w j:Rat)*PinSample.valueAt j.val f L))).sum=(Series w:Rat)*(S.map f).sum*((S.length:Rat)⁻¹)
  rw [List.map_congr_left (fun j _ => step j),rat_sum_map_scale,Orientation.series_map,cast_sum_nat]
  simp only [List.map_map,Function.comp_def]
  grind

theorem weighted_set_mean (h : {h // h∈H}) (w : Fin h.val.pins→Nat)
    (Y : List (Fin v)) :
    PinSample.takeMean (B.fibre h).bank h.val.pins
      (fun L => (B.weightedValue h w (fixedSetValue Y) L:Rat))=
      (Series w:Rat)*((B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip∈Y)):Rat)*
        ((B.fibre h).bank.length:Rat)⁻¹ := by
  rw [B.weighted_value_mean]
  have eq : (fun k => (fixedSetValue Y (B.copyName k):Rat))=
    (fun k => if decide ((B.copyName k).tip∈Y) then (1:Rat) else 0) := by
    funext k
    by_cases e : (B.copyName k).tip∈Y <;> simp [fixedSetValue,e]
  rw [eq,←sum_filter_as_ite,rat_sum_const,Rat.mul_one,List.countP_eq_length_filter]

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
