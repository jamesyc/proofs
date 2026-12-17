module
public import BHPT.PathCaseP3MarkedRow
public import BHPT.TerminalMarkBank

@[expose] public section

/-! Exact width bookkeeping for mixed P3 reads. Markers widen the
read set, not the term's coefficient range; the cost of a marker is
charged at its genuine keep/thinning addresses. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g : Nat}

def markAddresses (W : List (RawAddress v g×Bool)) : List (Address v g) :=
  W.flatMap fun a=>fibers a.1

def liftRead (R : RangedRead (NativePort v g)) : RangedRead (Address v g) where
  addresses := R.addresses.map embed
  eval ω := R.eval (realKeep ω)
  reads ω φ h := R.reads (realKeep ω) (realKeep φ) (fun a ha=>h _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  width := R.width
  width_nonneg := R.width_nonneg
  range ω φ := R.range (realKeep ω) (realKeep φ)

theorem lift_width {ι : Type} (I : List ι) (R : ι→RangedRead (NativePort v g))
    (a : Address v g) : addressWidth (I.map fun i=>liftRead (R i)) a=nativeWidth (I.map R) a := by
  cases a with
  | inl x =>
    change addressWidth _ _ = addressWidth (I.map R) (fromRaw x)
    unfold addressWidth
    simp only [List.map_map,Function.comp_def,liftRead]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have h : Sum.inl x∈(R i).addresses.map embed ↔ fromRaw x∈(R i).addresses := by
      constructor
      · rintro ha
        obtain ⟨u,hu,e⟩ := List.mem_map.mp ha
        have eu : u=fromRaw x := embed_inj (e.trans (show embed (fromRaw x)=Sum.inl x by simp [embed]).symm)
        exact eu ▸ hu
      · intro h
        exact List.mem_map.mpr ⟨_,h,by simp [embed]⟩
    simp [h]
  | inr a =>
    unfold addressWidth nativeWidth
    rw [List.map_map]
    have h (i : ι) : (Sum.inr a : Address v g)∉(R i).addresses.map embed := by
      intro hp
      obtain ⟨u,_,e⟩ := List.mem_map.mp hp
      exact Sum.inl_ne_inr e
    simp only [Function.comp_def,liftRead,h,ite_false,rat_sum_const,Rat.mul_zero]

def markRead (R : RangedRead (NativePort v g)) (W : List (RawAddress v g×Bool))
    (zero : ∀ ω,Box (R.eval ω) R.width) : RangedRead (Address v g) where
  addresses := (liftRead R).addresses ++ markAddresses W
  eval ω := if takes W (raw ω) then R.eval (realKeep ω) else 0
  reads ω φ h := by
    dsimp only
    have e : takes W (raw ω)=takes W (raw φ) := by
      have bit (a : RawAddress v g×Bool) (ha : a∈W) : raw ω a.1=raw φ a.1 :=
        read_fiber (fun x hx=>h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,hx⟩)))
      apply Bool.eq_iff_iff.mpr
      simp only [takes,List.all_eq_true]
      constructor <;> intro f a ha
      · rw [←bit a ha]; exact f a ha
      · rw [bit a ha]; exact f a ha
    have r := (liftRead R).reads ω φ (fun a ha=>h a (List.mem_append_left _ ha))
    change R.eval (realKeep ω)=R.eval (realKeep φ) at r
    rw [e,r]
  width := R.width
  width_nonneg := R.width_nonneg
  range ω φ := by
    cases e : takes W (raw ω) <;> cases f : takes W (raw φ)
    · simpa only [e,f,Bool.false_eq_true,ite_false,Rat.zero_add] using R.width_nonneg
    · have h := (zero (realKeep φ)).1
      simp only [Bool.false_eq_true,ite_false,ite_true]
      grind only
    · simpa only [e,f,Bool.false_eq_true,ite_false,ite_true,Rat.zero_add] using (zero (realKeep ω)).2
    · simpa only [e,f,ite_true] using R.range (realKeep ω) (realKeep φ)

theorem width_sum_bound {ι : Type} (I : List ι) (R : ι→RangedRead (NativePort v g))
    (W : ι→List (RawAddress v g×Bool)) (zero : ∀ i ω,Box ((R i).eval ω) (R i).width)
    (a : Address v g) (cap : Rat) (hcap : ∀ i∈I,(R i).width≤cap) :
    addressWidth (I.map fun i=>markRead (R i) (W i) (zero i)) a ≤
      nativeWidth (I.map R) a +
        ((I.filter fun i=>decide (a∈markAddresses (W i))).length:Rat)*cap := by
  rw [←lift_width I R a,←rat_sum_const (I.filter _) cap,sum_filter_as_ite]
  unfold addressWidth
  simp only [List.map_map,Function.comp_def,markRead,List.mem_append,decide_eq_true_eq]
  rw [←rat_sum_map_add]
  apply rat_sum_map_le
  intro i hi
  have h := (R i).width_nonneg
  have hc := hcap i hi
  by_cases p : a∈(liftRead (R i)).addresses <;>
    by_cases q : a∈markAddresses (W i) <;> simp [p,q,Rat.add_zero,Rat.zero_add] <;> first | exact hc | exact Rat.le_refl | (change (R i).width ≤ (R i).width+cap; grind)

end BHPT.PathCase.RawThin
