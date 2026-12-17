module
public import BHPT.TerminalPhysicalPrimaryTail
public import BHPT.TerminalNativePaidSlot

@[expose] public section

/-! # Physical-edge error: bound the two host ledgers on the actual chronology

The dual contacts are already charged by the guard. For the ordinary
point-law error it suffices to control the *unweighted nonhub source
degrees*, not a separate comparison to a cut-law mean. Register one
upper alarm per host in the same reached run as all signed tests. -/

namespace BHPT.AtomPrep.FamilyAnchorState
open PinMerge Coins Nibble Binary Decomp AtomDecomposition
variable {g K v n c : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

def nonhubWeights (D : AtomDecomposition F K) (w : SourceWeight F) : SourceWeight F :=
  fun i a => if a∉(D i).hubs then w i a else 0

def nonhubDegrees (D : AtomDecomposition F K) : SourceWeight F :=
  nonhubWeights D (fun i => (F i).graph.degree)

theorem ledger_paid_by_measure {R : D.Expansion} (H : BulkBoard R v c)
    (P : FamilyAnchorState D v O E) (done : P.done) (label : H.label=P.label)
    (w : SourceWeight F) (z : Fin v) :
    H.hostLedger z w=P.measuredWeight (nonhubWeights D w) [z] := by
  rw [BulkBoard.hostLedger,measuredWeight,Orientation.series_map,label]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [measuredRow,P.full_placed done]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases x : P.label i a=z <;> simp [nonhubWeights,x]

theorem ledger_links_paid {R : D.Expansion} (H : BulkBoard R v c)
    (P : NativeAnchorState D v O E) (done : P.cur.done) (label : H.label=P.cur.label)
    {b : Nat} (paid : P.Priced b) (z : Fin v) :
    H.hostLedger z (fun i => (D i).linkDegree)≤P.cur.S.hostCap+b := by
  apply Nat.le_trans _ (paid.actual z)
  rw [paid.stocks,ledger_paid_by_measure H P.cur done label,measuredWeight,sourceColumn]
  apply series_le
  intro i
  unfold measuredRow sourceRow
  apply DegreeLedger.sum_map_le
  intro a _
  by_cases e : P.cur.label i a=z
  · simp only [e,List.mem_singleton,ite_true,nonhubWeights,anchorCharge]
    split <;> omega
  simp only [List.mem_singleton,ite_eq_right e]
  exact Nat.zero_le _

theorem nonhub_degree_inventory (good : D.Sound) (fit : Fits n F)
    (order : v=hostOrder n) : D.mass (nonhubDegrees D)≤v*v := by
  have step (i : Fin g) : ((D i).anchors.map (nonhubDegrees D i)).sum ≤ 2*(F i).size := by
    have h := Tariff.nodup_le (good i).anchorsDistinct
      (J:=List.finRange (F i).order) (fun _ _ => List.mem_finRange _) (F i).graph.degree
    rw [(F i).graph.degree_sum _ (List.nodup_finRange _)
      (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)] at h
    apply Nat.le_trans _ h
    apply DegreeLedger.sum_map_le
    intro a _
    unfold nonhubDegrees nonhubWeights
    split
    · exact Nat.le_refl _
    exact Nat.zero_le _
  rw [mass,Orientation.series_map]
  apply Nat.le_trans (DegreeLedger.sum_map_le _ _ _ (fun i _ => step i))
  have q := SmallCore.mass_scale (List.finRange g) 2 (fun i => (F i).size)
  unfold SmallCore.mass at q
  rw [q,←Orientation.series_map]
  have h := Nat.mul_le_mul_left 2 fit.2
  rw [hostBudget,←order,←Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right v (by rw [order,hostOrder];omega))

namespace NativeAnchorRun

def loadBits (v : Nat) := v.log2+5
def loadMultiple (C : Nat) := 2*(8*C+1)

private theorem twice_floor {a b : Nat} (b0 : 0<b) (ab : b≤a) :
    a≤2*(a/b)*b := by
  have h := Nat.lt_mul_div_succ a b0
  have g := Nat.mul_le_mul_left b (Nat.div_pos ab b0)
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [Nat.mul_one] at g
  rw [Nat.mul_assoc,Nat.mul_comm (a/b)]
  omega

theorem degree_load_bits (lv : 16≤v.log2) :
    0<loadBits v ∧ loadBits v≤v ∧ loadBits v≤logPower v := by
  have h : loadBits v≤v.log2^3 := by
    have q := Nat.mul_le_mul_left v.log2 lv
    have a := Nat.pow_le_pow_right (show 0<v.log2 by omega) (show 2≤3 by decide)
    rw [Nat.pow_two] at a
    unfold loadBits
    omega
  exact ⟨by unfold loadBits;omega,Nat.le_trans h (log_cube _ lv),
    Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<v.log2) (show 3≤10 by decide))
      (Nat.pow_le_pow_left (Nat.le_max_right _ _) _))⟩

private theorem load_price {C d : Nat} (C0 : 0<C) (hC : 2*C≤v) (d0 : 0<d) (hd : d≤v) :
    v*v≤(v/d*(v/(2*C)))*(8*C*d) ∧
    2*(v/d)*(8*C*d+d)≤loadMultiple C*v := by
  have a := twice_floor d0 hd
  have b := twice_floor (by omega : 0<2*C) hC
  have p := Nat.div_mul_le_self v d
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul a b)
    rw [show 8=2*2*2 from rfl]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [show 8*C*d+d=(8*C+1)*d by rw [Nat.add_mul,Nat.one_mul],loadMultiple]
    calc
      _ = 2*(8*C+1)*(v/d*d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ p

/-- No entropy penalty per guest. The same fixed degree is tested at
one literal receiving address; the word of guests may be interleaved. -/
private theorem scheduled_degree_cap {d : Nat} (cap : D.NonhubCap d) (W : List (Fin g)) :
    ∀ b∈scheduledWeights D (nonhubDegrees D) W,b≤d := by
  induction W with
  | nil => simp [scheduledWeights]
  | cons i W ih =>
    intro b h
    rw [scheduledWeights] at h
    rcases List.mem_cons.mp h with rfl|h
    · split
      · unfold nonhubDegrees nonhubWeights
        split
        · exact cap i _ (by assumption)
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    exact ih b h

private theorem price_rate {b C : Nat} {p : Rat} (b0 : 0<b) (C0 : 0<C) (p0 : 0≤p)
    (rate : (v:Rat)*p≤(C:Rat)) :
    let s := (2*(b:Rat))⁻¹
    0≤s ∧ (∀ x≤b,(x:Rat)*s≤1/2) ∧ 1≤((2*b:Nat):Rat)*s ∧
      ((b*(v/(2*C)):Nat):Rat)*(2*s*(1*p))≤1/2 := by
  intro s
  have bp : 0<2*(b:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr b0)
  have p1 : 0≤s := Rat.le_of_lt (Rat.inv_pos.mpr bp)
  have bs : 2*(b:Rat)*s=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt bp)
  refine ⟨p1,fun x hi=>?_,?_,?_⟩
  · have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hi) p1
    grind
  · rw [Rat.natCast_mul,Rat.natCast_ofNat,bs]
    exact Rat.le_refl
  · let q := ((v/(2*C):Nat):Rat)
    have x := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self v (2*C))
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at x
    have y := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right x p0) rate
    have z : q*p≤1/2 := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr C0)
      change q*(2*(C:Rat))*p≤(C:Rat) at y
      grind
    rw [Rat.natCast_mul]
    change (b:Rat)*q*(2*s*(1*p))≤1/2
    rw [show (b:Rat)*q*(2*s*(1*p))=2*(b:Rat)*s*(q*p) by grind,bs,Rat.one_mul]
    exact z

variable {p : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E} {W : List (Fin g)}
    (L : NativeAnchorRun good p A W) {C : Nat}

structure DegreeTerms (D : AtomDecomposition F K) (v C : Nat) (p : Rat) : Prop where
  size : ∃ n,Fits n F ∧ v=hostOrder n
  large : 16≤v.log2
  positive : 0<C
  few : 2*C≤v
  lawful : 0≤p
  rate : (v:Rat)*p≤(C:Rat)
  cap : D.NonhubCap (v/loadBits v)

theorem DegreeTerms.of_scale {w l : Nat}
    (S : Stage F K w l v) (crop : S.Crops) (fit : Fits n F) (order : v=hostOrder n)
    (big : 16≤v.log2) (C0 : 0<C) (few : 2*C≤v)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(C:Rat)) (sc : AnchorScale w K v) :
    DegreeTerms (S.result crop) v C p := by
  obtain ⟨pos,_,lim⟩ := degree_load_bits big
  refine ⟨⟨n,fit,order⟩,big,C0,few,p0,rate,fun i a h => ?_⟩
  exact Nat.le_trans (S.caps crop i a h)
    ((Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.mul_le_mul_left _ lim) sc.sparse))

variable (bal : A.cur.todoBalance W) (terms : DegreeTerms D v C p)

include bal terms in
theorem nonhub_degree_upper_tail (y : Fin v) :
    (2:Rat)^loadBits v*L.mean (fun Q _ => indicator
      (decide (A.cur.measuredWeight (nonhubDegrees D) [y]+loadMultiple C*v≤
        Q.cur.measuredWeight (nonhubDegrees D) [y])))≤1 := by
  obtain ⟨d0,dv,_⟩ := degree_load_bits terms.large
  let d := loadBits v
  let b := v/d
  obtain ⟨sumCap,target⟩ := load_price terms.positive terms.few d0 dv
  obtain ⟨s0,width,rise,fall⟩ := price_rate (Nat.div_pos dv d0) terms.positive terms.lawful terms.rate
  obtain ⟨n,fit,order⟩ := terms.size
  have recrop : D.Recrop D := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ a m => ⟨a,m,List.Subset.refl _,List.Subset.refl _⟩⟩
  have all := Nat.le_trans (BulkPulse.scheduled_total L bal recrop (nonhubDegrees D))
    (nonhub_degree_inventory good fit order)
  exact L.actual_weighted_dyadic_tail bal (nonhubDegrees D) [y] terms.lawful _ s0
    (fun k h => width k (scheduled_degree_cap terms.cap W k h))
    (2*b) (b*(v/(2*C))) (8*C*d) d (loadMultiple C*v) rise fall
    (Nat.le_trans all sumCap) target

noncomputable def nonhubAlarm (y : Fin v) : L.Alarm where
  fail Q _ := decide (A.cur.measuredWeight (nonhubDegrees D) [y]+loadMultiple C*v≤
    Q.cur.measuredWeight (nonhubDegrees D) [y])
  cost := 1/((2:Rat)^loadBits v)
  upper := by
    have h : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h),Rat.mul_comm]
    exact L.nonhub_degree_upper_tail bal terms y

noncomputable def nonhubMenu : List L.Alarm := (List.finRange v).map (L.nonhubAlarm bal terms)

theorem nonhub_menu_fee :
    ((L.nonhubMenu bal terms).map Alarm.cost).sum<1/16 := by
  have p : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
  have x : 16*(v:Rat)<(2:Rat)^loadBits v := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=v)) (by decide : 0<16)
    have eq : 2^loadBits v=16*2^(v.log2+1) := by
      rw [show loadBits v=4+(v.log2+1) by unfold loadBits;omega,Nat.pow_add]
    rw [←eq] at h
    simpa only [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr h
  unfold nonhubMenu
  simp only [List.map_map,Function.comp_def,nonhubAlarm,rat_sum_const,List.length_finRange]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
  rw [Rat.mul_assoc (v:Rat),Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind

theorem nonhub_menu_pass {R : D.Expansion} (H : BulkBoard R v c)
    {tr : Trace v} (reach : L.Reaches Z tr) (label : H.label=Z.cur.label)
    (pass : ∀ a∈L.nonhubMenu bal terms,a.fail Z tr=false) (z : Fin v) :
    H.hostLedger z (fun i => (F i).graph.degree)<
      A.cur.measuredWeight (nonhubDegrees D) [z]+loadMultiple C*v := by
  rw [ledger_paid_by_measure H Z.cur (reach.length_done L).2 label]
  have h := pass _ (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)
  exact Nat.lt_of_not_ge (of_decide_eq_false h)

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState
