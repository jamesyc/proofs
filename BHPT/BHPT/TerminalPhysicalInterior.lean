module
public import BHPT.TerminalPhysicalMeasure
public import BHPT.AtomBulkFinishGauge
public import BHPT.AtomBulkFinishColumnReads
public import BHPT.AtomDecompAPgoal

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp PinColor
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
  {R : D.Expansion}

namespace SeatPlan
variable (S : SeatPlan R v)

/-- Fixed before either the color experiment or the anchor run. The
same input lists appear in the realized board, independent of labels. -/
noncomputable def interiorLoad (i : Fin g) (y z : Fin v) : Rat :=
  ((D.atGuest i).map fun a =>
    (((BulkSeed.emptyRow (R:=R) (S.witness a) a).inside.length:Nat):Rat)*
     BulkBoard.joint (S.law a) y z).sum

theorem joint_cap (a : Fin D.jobs.length) (y z : Fin v) :
    BulkBoard.joint (S.law a) y z ≤ 2*((v:Rat)*S.p)^2 := by
  let L := S.law a
  let T := S.trials a
  have pn : 0≤S.p := Rat.le_trans
    (Rat.mul_nonneg (Rat.le_of_lt (L.first_pos y)) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr T.order_pos)))) (T.point true y)
  have lim (x q : Fin v) : L.joint (x,q)≤((v:Rat)*S.p)^2 := by
    have a1 : L.onHost x≤S.p := T.point true x
    have b1 : L.forward x q≤S.p := T.transition true x q
    have a0 : 0≤L.onHost x := Rat.mul_nonneg (Rat.le_of_lt (L.first_pos x))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr T.order_pos)))
    have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a1 (forward_nonneg L x q))
      (Rat.mul_le_mul_of_nonneg_left b1 pn)
    rw [forward_pair_probability] at h
    have h := Rat.mul_le_mul_of_nonneg_right h (show 0≤(v:Rat)*(v:Rat) from Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos
      (Rat.natCast_pos.mpr T.order_pos) (Rat.natCast_pos.mpr T.order_pos)))] at h
    rw [show ∀ a : Rat,a^2=a*a from fun a => by simp [Rat.pow_succ]]
    grind
  unfold BulkBoard.joint
  have l := lim y z
  have h := lim z y
  grind

theorem inside_le_free (a : Fin D.jobs.length) :
    (BulkSeed.emptyRow (R:=R) (S.witness a) a).inside.length≤
      (BulkSeed.emptyRow (R:=R) (S.witness a) a).free := by
  let E := BulkSeed.rooted (R:=R) (S.witness a) a
  rw [←E.all_inside.length_eq]
  simp only [List.length_flatMap]
  have q := DegreeLedger.sum_map_le (List.finRange _) (fun x => (E.parentRows x).length)
    (fun _ => 1) (fun x _ => by unfold RootedBulk.parentRows; split <;> simp)
  rw [DegreeLedger.sum_map_const,List.length_finRange,Nat.one_mul] at q
  exact q

theorem interior_bound (fresh : D.Sound) (i : Fin g) (y z : Fin v) (within : (F i).order≤v) :
    0≤S.interiorLoad i y z ∧ S.interiorLoad i y z≤2*((v:Rat)*S.p)^2*(v:Rat) := by
  unfold interiorLoad
  constructor
  · apply sum_nonneg
    intro a _
    exact Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.add_nonneg ((S.law a).joint_nonneg _) ((S.law a).joint_nonneg _))
  let q := 2*((v:Rat)*S.p)^2
  have q0 : 0≤q := by
    apply Rat.mul_nonneg (by decide)
    let x := (v:Rat)*S.p
    change 0≤x^2
    by_cases hx : 0≤x
    · exact Rat.pow_nonneg hx
    have nh : 0≤-x := by grind
    have h := Rat.pow_nonneg (n:=2) nh
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at h ⊢
    grind
  have B := rat_sum_map_le (D.atGuest i) _ (fun a=>q*((D.chamber i a).length:Rat))
    (fun a m => by
      have hf := S.inside_le_free a
      have e := S.charged i m
      rw [List.length_finRange] at e
      have h := Rat.natCast_le_natCast.mpr (Nat.le_trans hf (Nat.le_of_eq e))
      rw [Rat.mul_comm q]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (S.joint_cap a y z) Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_right h q0))
  rw [rat_sum_map_scale] at B
  have h : (D.seats i).length≤v := by
    have p := (D.seats_all fresh i).length_eq
    simp only [List.length_append,List.length_finRange] at p
    omega
  have a : ((D.atGuest i).map (fun a => ((D.chamber i a).length:Rat))).sum=
      ((D.seats i).length:Rat) := by
    simp only [AtomDecomposition.seats,List.length_flatMap,PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  rw [a] at B
  exact Rat.le_trans B (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h) q0)

end SeatPlan

namespace BulkBoard
variable (B : BulkBoard R v c)

theorem interior_before (i : Fin g) (y z : Fin v) :
    B.before.interiorLoad i y z=B.wanted i y z := rfl

end BulkBoard

namespace InteriorProbe
variable {home : Fin g→Fin v→Prop} {r : Nat} (Q : BulkGround home r)
  (P : BulkPaint v g c) (I : BulkInk c) (S : SeatPlan R v) (y z : Fin v)

noncomputable def ports (i : Fin g) : List (BulkColor v g c) :=
  open Classical in
  if Q.common i [y,z] then
    [(guestSlotPort i y,I.ordinarySlot),(guestSlotPort i z,I.ordinarySlot)]
  else []

noncomputable def weight (i : Fin g) : Rat := open Classical in
  if Q.common i [y,z] then S.interiorLoad i y z/((v:Rat)^2) else 0

theorem ports_length (i : Fin g) : (ports Q I y z i).length≤2 := by
  unfold ports
  split <;> simp

theorem ports_far (r' : Nat) (rad : r'≤r) (i : Fin g) :
    BulkGauge.clean (ports Q I y z i) home r' := by
  unfold ports
  split
  · rename_i good
    change ([BulkWire.color (guestSlotPort i y) I.ordinarySlot,
      BulkWire.color (guestSlotPort i z) I.ordinarySlot] : List (BulkWire v g c)).Pairwise _
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
    intro u m
    rw [List.mem_singleton.mp m]
    unfold BulkWire.Separated PairWithin
    rw [BulkGauge.slot,BulkGauge.slot]
    rintro (h|h)
    · exact (List.pairwise_cons.mp good.2).1 z (by simp)
        (Q.inside _ _ (radius_widen rad (radius_reverse (hub_incidence_symm _) h.2)))
    · exact good.1 z (by simp) (Q.inside _ _ (radius_widen rad h.1))
  · exact List.Pairwise.nil

theorem ports_seen (i : Fin g) :
    BulkGauge.seen (ports Q I y z i) (.inr i) := by
  unfold ports BulkGauge.seen BulkGauge.wires
  split
  · intro w m
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact .inl (congrArg Prod.fst (BulkGauge.slot _ _ _)).symm
  · intro _ m; exact False.elim (List.not_mem_nil m)

theorem port_floor {ρ : Rat} (supply : InkSupply P I Q ρ) (i : Fin g) :
    ∀ a∈ports Q I y z i,ρ≤P.density a := by
  unfold ports
  split
  · rename_i h
    intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact supply.fresh _ _ (h.1 y (by simp)) _ (.inl rfl)
    · exact supply.fresh _ _ (h.1 z (by simp)) _ (.inl rfl)
  · intro _ m; exact False.elim (List.not_mem_nil m)

theorem ports_valid {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (i : Fin g) :
    BulkGauge.valid P (ports Q I y z i) :=
  fun a m => by have h := port_floor Q P I y z supply i a m; grind

private theorem density_fee {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ)
    (i : Fin g) (a : BulkColor v g c) (h : a∈ports Q I y z i) :
    0≤(P.density a)⁻¹ ∧ (P.density a)⁻¹≤ρ⁻¹ := by
  have x := ports_valid Q P I y z supply pos i a h
  have f := port_floor Q P I y z supply i a h
  have x' := Rat.le_of_lt (Rat.inv_pos.mpr x)
  refine ⟨x',?_⟩
  apply Rat.le_of_mul_le_mul_right _ x
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt x)]
  have p := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)] at p

def amplitude (S : SeatPlan R v) (ρ : Rat) : Rat :=
  (2*((v:Rat)*S.p)^2*ρ⁻¹*ρ⁻¹)/(v:Rat)

theorem coefficient (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (i : Fin g) :
    Box (weight Q S y z i*BulkGauge.gain P (ports Q I y z i)) (amplitude S ρ) := by
  have v0 : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have d0 := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  let A := 2*((v:Rat)*S.p)^2
  have h := S.interior_bound fresh i y z (within i)
  have a0 : 0≤A := by
    apply Rat.le_of_mul_le_mul_right _ v0
    rw [Rat.zero_mul]
    exact Rat.le_trans h.1 h.2
  have cap0 : 0≤amplitude S ρ := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg a0 d0) d0) (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  by_cases ok : Q.common i [y,z]
  · have dy := density_fee Q P I y z supply pos i (guestSlotPort i y,I.ordinarySlot)
      (by simp [ports,ok])
    have dz := density_fee Q P I y z supply pos i (guestSlotPort i z,I.ordinarySlot)
      (by simp [ports,ok])
    have simp_v : A*(v:Rat)*((v:Rat)*(v:Rat))⁻¹=A*(v:Rat)⁻¹ := by
      rw [Rat.inv_mul_rev]
      have u := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
      grind
    have hw : S.interiorLoad i y z/((v:Rat)^2)≤A/(v:Rat) := by
      rw [Rat.div_def, Rat.div_def,show (v:Rat)^2=(v:Rat)*(v:Rat) by simp [Rat.pow_succ]]
      rw [←simp_v]
      exact Rat.mul_le_mul_of_nonneg_right h.2
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos v0 v0)))
    have hw0 : 0≤S.interiorLoad i y z/((v:Rat)^2) :=
      Rat.mul_nonneg h.1 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos v0)))
    simp only [weight,ports,ite_eq_left ok,BulkGauge.gain,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Rat.mul_one]
    let a := (P.density (guestSlotPort i y,I.ordinarySlot))⁻¹
    let b := (P.density (guestSlotPort i z,I.ordinarySlot))⁻¹
    have zero := Rat.mul_nonneg hw0 (Rat.mul_nonneg dy.1 dz.1)
    have p := Rat.mul_le_mul_of_nonneg_right hw (Rat.mul_nonneg dy.1 dz.1)
    have q := Rat.mul_le_mul_of_nonneg_right dy.2 dz.1
    have t := Rat.mul_le_mul_of_nonneg_left dz.2 d0
    have hA := Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.mpr v0))
    have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans q t) hA
    have eq : amplitude S ρ=(A/(v:Rat))*(ρ⁻¹*ρ⁻¹) := by
      unfold amplitude; simp only [Rat.div_def,A]; grind
    refine ⟨?_,Rat.le_trans p (eq ▸ u)⟩
    exact Rat.le_trans (by grind) zero
  · simp only [weight,ite_eq_right ok,Rat.zero_mul]
    exact ⟨by grind,cap0⟩

noncomputable def column (K₀ : Rat) (p0 : 0≤K₀)
    (fee : ∀ i,Box (weight Q S y z i*BulkGauge.gain P (ports Q I y z i)) K₀) :
    BulkColumn v g c where
  count := g
  arity := 2
  key := Sum.inr
  coverage := by
    intro L nd Y hit
    have p := injective_image_le L Y Sum.inr nd (fun _ _ h => Sum.inr.inj h) hit
    omega
  wires := fun i => BulkGauge.wires (ports Q I y z i)
  width := fun i => by rw [BulkGauge.length]; exact ports_length Q I y z i
  reads := ports_seen Q I y z
  coeff := fun i => weight Q S y z i*BulkGauge.gain P (ports Q I y z i)
  cap := K₀
  cap0 := p0
  small := fee

variable (K₀ : Rat) (p0 : 0≤K₀)
    (fee : ∀ i,Box (weight Q S y z i*BulkGauge.gain P (ports Q I y z i)) K₀)

theorem far (r' : Nat) (rad : r'≤r) :
    (column Q P I S y z K₀ p0 fee).Far home r' := ports_far Q I y z r' rad

theorem estimate {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) :
    (column Q P I S y z K₀ p0 fee).Estimate P=
      ((List.finRange g).map (weight Q S y z)).sum := by
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (weight Q S y z i*BulkGauge.gain P (ports Q I y z i))*
    ((BulkGauge.wires (ports Q I y z i)).map (BulkWire.prediction P)).prod=_
  rw [Rat.mul_assoc,BulkGauge.exact_mean P _ (ports_valid Q P I y z supply pos i),Rat.mul_one]

theorem score (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) :
    scoreOf ((column Q P I S y z K₀ p0 fee).late P d k ω) σ =
      ((List.finRange g).map fun i => weight Q S y z i*
        BulkGauge.active P (ports Q I y z i) (BulkGauge.state P d k ω) σ).sum := by
  rw [BulkColumn.late,BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (weight Q S y z i*BulkGauge.gain P (ports Q I y z i))*
    productValue ((BulkGauge.wires (ports Q I y z i)).map (BulkWire.late P d k ω)) σ=_
  rw [Rat.mul_assoc,BulkGauge.exact_live]

theorem calibrated (M : Nat) (house : g≤2*v) (fits : (2*v:Nat)*K₀≤(M:Rat)) :
    (column Q P I S y z K₀ p0 fee).Calibrated M := by
  refine ⟨show 0<2 from by decide,?_ ,?_⟩
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (show v≤2*v by omega)) p0) fits
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr house) p0) fits

theorem cost :
    (column Q P I S y z K₀ p0 fee).cost P≤(g:Rat)*(2*K₀) := by
  unfold BulkColumn.cost
  have h := rat_sum_map_le (List.finRange g) _ (fun _=>2*K₀)
    (fun i _ => by
      change (weight Q S y z i*BulkGauge.gain P (ports Q I y z i)).abs*
        (((BulkGauge.wires (ports Q I y z i)).length:Nat):Rat)*
        ((BulkGauge.wires (ports Q I y z i)).map (BulkWire.allow P)).prod≤_
      rw [BulkGauge.cost,BulkGauge.length,Rat.mul_one]
      let C := weight Q S y z i*BulkGauge.gain P (ports Q I y z i)
      have abs : C.abs≤K₀ := by
        have h := fee i
        unfold Box at h
        by_cases p : 0≤C
        · rw [Rat.abs_of_nonneg p]; exact h.2
        have eq : C.abs=-C := by rw [Rat.abs_of_nonpos (by grind)]
        rw [eq]; grind
      have a := Rat.mul_le_mul_of_nonneg_right abs (show 0≤(((ports Q I y z i).length:Nat):Rat) from Rat.natCast_nonneg)
      have b := Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (ports_length Q I y z i)) p0
      rw [Rat.mul_comm 2 K₀]
      exact Rat.le_trans a b)
  rw [rat_sum_const,List.length_finRange] at h
  exact h

/-- Upper estimate for the whole two-orientation interior mass.
Illegal guest/edge terms are removed in the actual pre-draw row.
They do not need a separate error when estimating from above. -/
theorem upper {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ)
    (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) (δ e : Rat) (e0 : 0≤e)
    (h : (column Q P I S y z K₀ p0 fee).Read P d k ω σ δ e) :
    ((List.finRange g).map fun i => weight Q S y z i*
      BulkGauge.active P (ports Q I y z i) (BulkGauge.state P d k ω) σ).sum ≤
      ((List.finRange g).map fun i => S.interiorLoad i y z/((v:Rat)^2)).sum+
        (3*δ+(g:Rat)*(2*K₀)*e) := by
  have p := h.2
  rw [score Q P I S y z K₀ p0 fee,estimate Q P I S y z K₀ p0 fee supply pos] at p
  have m := rat_sum_map_le (List.finRange g) (weight Q S y z)
    (fun i=>S.interiorLoad i y z/((v:Rat)^2)) (fun i _ => by
      unfold weight; split
      · exact Rat.le_refl
      exact Rat.mul_nonneg (S.interior_bound fresh i y z (within i)).1
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos
          (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))))
  have t := Rat.mul_le_mul_of_nonneg_right (cost Q P I S y z K₀ p0 fee) e0
  grind


theorem amplitude_nonneg (ρ : Rat) (pos : 0<ρ) (v0 : 0<v) :
    0≤amplitude S ρ := by
  have sq : ∀ a : Rat,0≤a^2 := by
    intro a
    by_cases h : 0≤a
    · exact Rat.pow_nonneg h
    have n := Rat.pow_nonneg (n:=2) (show 0≤-a by grind)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at n ⊢
    grind
  have d := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (sq _)) d) d) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))

theorem calibration_fee (ρ : Rat) (v0 : 0<v) :
    ((2*v:Nat):Rat)*amplitude S ρ=4*((v:Rat)*S.p)^2*ρ⁻¹*ρ⁻¹ := by
  rw [Rat.natCast_mul,amplitude,Rat.div_def]
  have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  grind

noncomputable def menu (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (v0 : 0<v) : List (BulkColumn v g c) :=
  (List.finRange v).flatMap fun y => (List.finRange v).map fun z =>
    column Q P I S y z (amplitude S ρ) (amplitude_nonneg S ρ pos v0)
      (coefficient Q P I S y z fresh within supply pos)

theorem menu_count (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (v0 : 0<v) :
    (menu Q P I S fresh within supply pos v0).length=v^2 := by
  unfold menu
  simp only [List.length_flatMap,List.length_map,List.length_finRange,DegreeLedger.sum_map_const,
    Nat.pow_two]

theorem menu_mem (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (v0 : 0<v) :
    column Q P I S y z (amplitude S ρ) (amplitude_nonneg S ρ pos v0)
      (coefficient Q P I S y z fresh within supply pos)∈menu Q P I S fresh within supply pos v0 :=
  List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩

theorem menu_ready (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (v0 : 0<v)
    (r' : Nat) (rad : r'≤r) (M : Nat) (house : g≤2*v)
    (fits : 4*((v:Rat)*S.p)^2*ρ⁻¹*ρ⁻¹≤(M:Rat)) :
    ∀ C∈menu Q P I S fresh within supply pos v0,
      C.Calibrated M ∧ C.Far home r' ∧ C.arity=2 := by
  intro _ m
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact ⟨calibrated Q P I S y z _ _ _ M house (by rwa [calibration_fee S ρ v0]),
    far Q P I S y z _ _ _ r' rad,rfl⟩


end InteriorProbe
namespace BulkBoard
variable (B : BulkBoard R v c)

/-- Interpret the checked column on the exact provisional board,
not on an independent ticket draw. -/
theorem interior_actual_row (y z : Fin v) (i : Fin g) :
    InteriorProbe.weight B.ground B.before y z i*
      BulkGauge.active B.paint (InteriorProbe.ports B.ground B.ink y z i) B.status B.tape =
      B.interiorMeasure i y z/((v:Rat)^2) := by
  classical
  unfold InteriorProbe.weight InteriorProbe.ports interiorMeasure
  by_cases h : B.ground.common i [y,z]
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,B.interior_before]
    change (B.wanted i y z/(v:Rat)^2)*(slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*
      (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i z*1))=_
    simp only [Rat.mul_one,Rat.div_def]
    grind
  · simp only [h,ite_false,Rat.zero_mul,Rat.div_def]

end BulkBoard

end BHPT.AtomPrep.PinMerge
