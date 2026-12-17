module
public import BHPT.PathChestCutCalibrate

@[expose] public section

/-! Whole-bank J2 anchor calibration by conservation on the actual roster.
No new side test is used: a common per-host count center and the C payment
cap yield both bank totals on any active side layout. -/
namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.Nibble Engine

variable {b m t : Nat} {H : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

namespace J2AnchorCensus

private theorem named_side {L : SideLayout b} {side : V→Bool}
    (sl : ∀ i, side (L.left.toFun i)=false)
    (sr : ∀ i, side (L.right.toFun i)=true) (s : Bool) (i : Fin b) :
    side (FStock.named L s i) = s := by
  cases s
  · exact sl i
  · exact sr i

private theorem named_active (L : SideLayout b) (s : Bool) (i : Fin b) :
    FStock.named L s i ≠ L.special := by
  cases s
  · exact L.left_active i
  · exact L.right_active i

private theorem active_names (L : SideLayout b) (side : V→Bool)
    (sl : ∀ i, side (L.left.toFun i)=false)
    (sr : ∀ i, side (L.right.toFun i)=true) (s : Bool) :
    ((sideList side s).filter fun x => decide (x≠L.special)).Perm
      ((List.finRange b).map (FStock.named L s)) := by
  have nd := ((List.nodup_finRange _).filter (fun x : V => side x == s)).filter
    (fun x => decide (x≠L.special))
  have ns : ((List.finRange b).map (FStock.named L s)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne e =>
      ne ((FStock.embed L s).injective e))
  apply (List.perm_ext_iff_of_nodup nd ns).mpr
  intro x
  simp only [List.mem_filter,beq_iff_eq,decide_eq_true_eq,List.mem_map,List.mem_finRange,true_and]
  constructor
  · intro h
    rcases L.exhaustive x with e|⟨i,e⟩|⟨i,e⟩
    · exact False.elim (h.2 e)
    · have f : s=false := h.1.symm.trans (e ▸ sl i)
      subst s
      exact ⟨i,e⟩
    · have f : s=true := h.1.symm.trans (e ▸ sr i)
      subst s
      exact ⟨i,e⟩
  · rintro ⟨i,rfl⟩
    exact ⟨named_side sl sr s i,named_active L s i⟩

private theorem remove_zero (S : List V) (o : V) (q : V→Int) (h : q o=0) :
    (S.map q).sum=((S.filter fun x => decide (x≠o)).map q).sum := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    by_cases e : a=o
    · subst a
      simp [h,ih]
    · simp [e,ih]

private theorem special_zero (Y : EBook I H t) (L : SideLayout b)
    (a : ∀ i,Y.start i≠L.special ∧ Y.stop i≠L.special) :
    endIncidence L.special (rosterPairs Y.roster)=0 := by
  change endIncidence L.special ((List.finRange t).map fun i => (Y.start i,Y.stop i))=0
  simp only [endIncidence,List.map_map]
  have q (i : Fin t) : point L.special (Y.start i)+point L.special (Y.stop i)=0 := by
    simp [point,Ne.symm (a i).1,Ne.symm (a i).2]
  change ((List.finRange t).map fun i => point L.special (Y.start i)+point L.special (Y.stop i)).sum=0
  rw [List.map_congr_left (fun i _ => q i),DegreeLedger.sum_map_const,Nat.zero_mul]

private theorem int_map_perm {α : Type} {S T : List α} (h : S.Perm T) (f : α→Int) :
    (S.map f).sum=(T.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y L => simp [Int.add_left_comm]
  | trans _ _ p q => exact p.trans q

private theorem cast_sum {α : Type} (S : List α) (f : α→Int) :
    (((S.map f).sum:Int):Rat)=(S.map fun i => (f i:Rat)).sum := by
  induction S with
  | nil => simp
  | cons a S ih => simp [List.sum_cons,Rat.intCast_add,ih]

theorem on_bank (Y : EBook I H t) (L : SideLayout b) (s : Bool)
    (sl : ∀ i, Y.side (L.left.toFun i)=false)
    (sr : ∀ i, Y.side (L.right.toFun i)=true)
    (active : ∀ i,Y.start i≠L.special ∧ Y.stop i≠L.special) :
    (anchorTotal Y s:Rat)=
      ((List.finRange b).map fun i =>
        (endIncidence (FStock.named L s i) (rosterPairs Y.roster):Rat)).sum := by
  let f := fun x : V => (endIncidence x (rosterPairs Y.roster):Int)
  change (((sideList Y.side s).map f).sum:Int).cast = _
  have z : f L.special=0 := by simp [f,special_zero Y L active]
  rw [remove_zero (sideList Y.side s) L.special f z,
    int_map_perm (active_names L Y.side sl sr s) f,cast_sum,List.map_map]
  simp only [Function.comp_def,f,Rat.intCast_natCast]

theorem total (Y : EBook I H t) :
    (anchorTotal Y false:Rat)+(anchorTotal Y true:Rat)=2*(t:Rat) := by
  rw [half_anchors,half_anchors]
  have q : anchorMass Y false+anchorMass Y true=(t:Rat) := by
    unfold anchorMass
    rw [←rat_sum_map_add]
    have e (p q : Bool) :
        ((EFlip.pointBit p false:Int):Rat)/2+((EFlip.pointBit q false:Int):Rat)/2+
        (((EFlip.pointBit p true:Int):Rat)/2+((EFlip.pointBit q true:Int):Rat)/2)=1 := by
      have h : (1:Rat)/2*2=1 := Rat.div_mul_cancel (by decide)
      cases p <;> cases q <;> simp [EFlip.pointBit,Rat.div_def,Rat.zero_mul,Rat.add_zero,Rat.zero_add]
      all_goals rw [Rat.div_def,Rat.one_mul] at h <;> grind only
    rw [List.map_congr_left (fun i _ => e (oldSides Y i) (lastSides Y i)),
      rat_sum_const,List.length_finRange,Rat.mul_one]
  grind only

private theorem sum_le {α : Type} (A : List α) (f g : α→Rat)
    (h : ∀ x∈A, f x≤g x) : (A.map f).sum≤(A.map g).sum := by
  induction A with
  | nil => exact Rat.le_refl
  | cons a A ih =>
    have p := h a (by simp)
    have q := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    grind only

private theorem near_sum {α : Type} (A : List α) (f : α→Rat) (c r : Rat)
    (h : ∀ x∈A, Near (f x) c r) :
    Near (A.map f).sum ((A.length:Rat)*c) ((A.length:Rat)*r) := by
  have u := sum_le A f (fun _ => c+r) (fun x hx => (h x hx).up)
  have d := sum_le A (fun _ => c) (fun x => f x+r) (fun x hx => (h x hx).down)
  rw [rat_sum_const,Rat.mul_add] at u
  rw [rat_sum_const,rat_sum_map_add,rat_sum_const] at d
  exact ⟨u,d⟩

/-- Each active bank has b vertices. Both totals are near the same b*c,
and together they count exactly 2t endpoint occurrences. -/
theorem anchor_near (Y : EBook I H t) (L : SideLayout b)
    (sl : ∀ i, Y.side (L.left.toFun i)=false)
    (sr : ∀ i, Y.side (L.right.toFun i)=true)
    (active : ∀ i,Y.start i≠L.special ∧ Y.stop i≠L.special)
    {c r : Rat} (rows : ∀ x ≠ L.special,
      Near (endIncidence x (rosterPairs Y.roster):Rat) c r) (s : Bool) :
    Near (anchorTotal Y s:Rat) (t:Rat) ((b:Rat)*r) := by
  have h (k : Bool) : Near (anchorTotal Y k:Rat) ((b:Rat)*c) ((b:Rat)*r) := by
    rw [on_bank Y L k sl sr active]
    simpa only [List.length_finRange] using near_sum (List.finRange b)
      (fun i => (endIncidence (FStock.named L k i) (rosterPairs Y.roster):Rat)) c r
      (fun i _ => rows _ (named_active L k i))
  obtain ⟨lu,ld⟩ := h false
  obtain ⟨ru,rd⟩ := h true
  have exactTotal := total Y
  cases s <;> exact ⟨by grind only,by grind only⟩

/-- A genuinely deleted original endpoint is paid once. The raw center
survives any orientation/reordering of the retained requests that
preserves their per-label incidence. -/
theorem after_C_anchors (Y : EBook I H t) (L : SideLayout b)
    (sl : ∀ i, Y.side (L.left.toFun i)=false)
    (sr : ∀ i, Y.side (L.right.toFun i)=true)
    (active : ∀ i,Y.start i≠L.special ∧ Y.stop i≠L.special)
    (raw spent : List (V×V))
    (invoice : ∀ x, endIncidence x raw =
      endIncidence x (rosterPairs Y.roster)+endIncidence x spent)
    {c z d : Rat}
    (early : ∀ x ≠ L.special, Near (endIncidence x raw:Rat) c z)
    (cap : ∀ x ≠ L.special, (endIncidence x spent:Rat)≤d) (s : Bool) :
    Near (anchorTotal Y s:Rat) (t:Rat) ((b:Rat)*(z+d)) := by
  refine anchor_near Y L sl sr active (c:=c) (r:=z+d) ?_ s
  intro x hx
  obtain ⟨u,l⟩ := early x hx
  have e := congrArg (fun n : Nat => (n:Rat)) (invoice x)
  simp only [Rat.natCast_add] at e
  have p := cap x hx
  have q : (0:Rat)≤(endIncidence x spent:Rat) := Rat.natCast_nonneg
  exact ⟨by grind only,by grind only⟩

private theorem normalized_incidence (X : List (V×V)) (x : V)
    (key : V×V→V×V) (reversal : ∀ p, key p=p ∨ key p=(p.2,p.1)) :
    endIncidence x (X.map key) = endIncidence x X := by
  simp only [endIncidence,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rcases reversal p with h | h
  · simp [h]
  · simp [h,Nat.add_comm]

/-- The concrete invoice can be discharged by the reversal-preserving
multiset of original pairs. In particular no 'one per different pair'
loss is assumed if multiple original guests request the same pair. -/
theorem orientation_invoice (Y : EBook I H t) (raw spent : List (V×V)) (x : V)
    (key : V×V→V×V) (reversal : ∀ p, key p=p ∨ key p=(p.2,p.1))
    (stock : (raw.map key).Perm ((rosterPairs Y.roster++spent).map key)) :
    endIncidence x raw = endIncidence x (rosterPairs Y.roster)+endIncidence x spent := by
  have j := ends_permute x stock
  rw [normalized_incidence _ _ key reversal,normalized_incidence _ _ key reversal,ends_concat] at j
  exact j

end J2AnchorCensus
end BHPT.PathCase.StageG
