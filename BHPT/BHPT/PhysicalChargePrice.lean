module
public import BHPT.PhysicalPressureSettlement

@[expose] public section

/-! Order-independent, uniform dyadic test for the actual combined
slot and link charge. This is a strict cutoff, not just a bound on
the allowed overshoot after a host has become saturated. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition Decomp
variable {g K v c : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
    {A Z : NativeAnchorState D v O E} {W : List (Fin g)}

def taxWidth (v : Nat) := v/loadBits v+1
def taxLimit (v c : Nat) := 2*loadMultiple c*v

theorem tax_scale (big : 16≤v.log2) (c0 : 0<c) (c1 : 2*c≤v)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c:Rat)) :
    let b := taxWidth v
    let t := (2*(b:Rat))⁻¹
    0≤t ∧ (∀ x≤b,(x:Rat)*t≤1/2) ∧ 1≤((2*b:Nat):Rat)*t ∧
      ((b*(v/(2*c)):Nat):Rat)*(2*t*(1*p))≤1/2 ∧
      2*v*v≤b*(v/(2*c))*(8*c*loadBits v) ∧
      2*b*(8*c*loadBits v+loadBits v)≤taxLimit v c := by
  intro b t
  obtain ⟨d0,dv,_⟩ := degree_load_bits big
  have b0 : 0<b := Nat.succ_pos _
  have bp := Rat.mul_pos (by decide : (0:Rat)<2) (Rat.natCast_pos.mpr b0)
  have t0 : 0≤t := Rat.le_of_lt (Rat.inv_pos.mpr bp)
  have e : 2*(b:Rat)*t=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt bp)
  refine ⟨t0,fun x h=>?_,?_,?_,?_,?_⟩
  · have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) t0
    grind only
  · rw [Rat.natCast_mul,Rat.natCast_ofNat,e];exact Rat.le_refl
  · have d := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self v (2*c))
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at d
    have j := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right d p0) rate
    have r : ((v/(2*c):Nat):Rat)*p≤1/2 := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr c0)
      grind only
    rw [Rat.natCast_mul]
    let q := ((v/(2*c):Nat):Rat)
    rw [show (b:Rat)*q*(2*t*(1*p))=2*(b:Rat)*t*(q*p) by grind only,e,Rat.one_mul]
    exact r
  · let d := loadBits v
    have a : v≤b*d := by
      rw [Nat.mul_comm]
      exact Nat.le_of_lt (Nat.lt_mul_div_succ v d0)
    have u : v≤4*c*(v/(2*c)) := by
      have x := Nat.lt_mul_div_succ v (by omega : 0<2*c)
      have y := Nat.mul_le_mul_left (2*c) (Nat.div_pos c1 (by omega))
      rw [Nat.mul_add,Nat.mul_one] at x
      rw [Nat.mul_one] at y
      rw [show 4*c=2*(2*c) by omega,Nat.mul_assoc]
      omega
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 a) u)
    rw [show 8=2*4 from rfl]
    unfold d
    exact Nat.le_of_eq (by ac_rfl)
  · have a : b*loadBits v≤2*v := by
      unfold b taxWidth
      rw [Nat.add_mul,Nat.one_mul]
      have x := Nat.div_mul_le_self v (loadBits v)
      omega
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_left (2*(8*c+1)) a) ?_)
    · rw [show 8*c*loadBits v+loadBits v=(8*c+1)*loadBits v by rw [Nat.add_mul,Nat.one_mul]]
      exact Nat.le_of_eq (by ac_rfl)
    · unfold taxLimit loadMultiple
      exact Nat.le_of_eq (by ac_rfl)

variable (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (terms : DegreeTerms D v c p) (f : SourceWeight F)
    (small : ∀ i,∀ x∈(D i).newOrder,f i x≤taxWidth v)
    (total : D.mass f≤2*v*v)

include small in
theorem scheduled_small : ∀ x∈scheduledWeights D f W,x≤taxWidth v := by
  induction W with
  | nil => simp [scheduledWeights]
  | cons i W ih =>
    intro x a
    rw [scheduledWeights] at a
    rcases List.mem_cons.mp a with rfl|m
    · split
      · exact small i _ (List.getElem_mem _)
      · exact Nat.zero_le _
    exact ih x m

noncomputable def taxAlarm (y : Fin v) : N.Alarm where
  fail P _ := decide (A.cur.measuredWeight f [y]+taxLimit v c≤P.cur.measuredWeight f [y])
  cost := 1/(2:Rat)^loadBits v
  upper := by
    obtain ⟨s0,l,r,h,tot,t⟩ := tax_scale terms.large terms.positive terms.few terms.lawful terms.rate
    have recrop : D.Recrop D := ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,
      fun _ a m=>⟨a,m,List.Subset.refl _,List.Subset.refl _⟩⟩
    have a := N.actual_weighted_dyadic_tail bal f [y] terms.lawful _ s0
      (fun x m=>l _ (scheduled_small (W:=W) f small x m)) (2*taxWidth v) (taxWidth v*(v/(2*c)))
      (8*c*loadBits v) (loadBits v) (taxLimit v c) r h
      (Nat.le_trans (BulkPulse.scheduled_total N bal recrop f) (Nat.le_trans total tot)) t
    have p : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm]
    exact a

noncomputable def taxMenu : List N.Alarm :=
  (List.finRange v).map (N.taxAlarm bal terms f small total)

theorem tax_menu_cost :
    ((N.taxMenu bal terms f small total).map Alarm.cost).sum<1/16 := by
  have h := N.nonhub_menu_fee bal terms
  simp only [nonhubMenu,taxMenu,List.map_map,Function.comp_def,nonhubAlarm,taxAlarm] at h ⊢
  exact h

theorem tax_menu_pass {tr : Trace v}
    (paid : ∀ a∈N.taxMenu bal terms f small total,a.fail Z tr=false) (y : Fin v) :
    Z.cur.measuredWeight f [y]<A.cur.measuredWeight f [y]+taxLimit v c :=
  Nat.lt_of_not_ge (of_decide_eq_false (paid _ (List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩)))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
