module
public import BHPT.TerminalOrdinaryIdeal
public import BHPT.AtomDecompATskip

@[expose] public section

/-! Quantify exactly the possible defect on clipped joint laws. Only
the original jobs at affected (host,partner) pairs pay this debit. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)

def localFlux (a : Fin D.jobs.length) (y z : Fin v) :=
  ((B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y))/2

noncomputable def damagedRoles (bad : Fin D.jobs.length→Fin v→Bool) :=
  ((List.finRange D.jobs.length).map fun a =>
    (RootedBulk.ordinarySize (S:=B.job a):Rat)*
      (((List.finRange v).filter (bad a)).length:Rat)).sum

theorem local_flux_nonneg (a : Fin D.jobs.length) (y z : Fin v) : 0≤B.localFlux a y z := by
  have z0 := (B.cell a).source.joint_nonneg (y,z)
  have y0 := (B.cell a).source.joint_nonneg (z,y)
  unfold localFlux
  exact Rat.mul_nonneg (Rat.add_nonneg z0 y0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))

theorem local_flux_loss (q : Fin v→Rat) (M : Rat) (qcap : ∀ z,q z≤M)
    (a : Fin D.jobs.length) (y : Fin v) (bad : Fin v→Bool)
    (sym : ∀ z,bad z=false→(B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y)=2*q z) :
    anchorSum q- M*(((List.finRange v).filter bad).length:Rat)≤anchorSum (B.localFlux a y) := by
  have h := rat_sum_map_le (List.finRange v)
    (fun z => q z-if bad z then M else 0) (B.localFlux a y) (fun z _ => by
      cases e : bad z
      · have a := sym z e
        unfold localFlux
        have n := Rat.mul_inv_cancel 2 (by decide)
        simp only [Bool.false_eq_true,ite_false,a,Rat.div_def]
        grind
      simp only [ite_true]
      have t := B.local_flux_nonneg a y z
      have j := qcap z
      grind)
  rw [rat_sum_map_sub] at h
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_comm _ M] at h
  exact h

theorem uncolored_defect (cost : D.Costed w v limit) (valid : ∀ i,(D i).Sound)
    (y : Fin v) (q : Fin v→Rat) (M : Rat) (q0 : 0≤anchorSum q) (qcap : ∀ z,q z≤M)
    (bad : Fin D.jobs.length→Fin v→Bool)
    (sym : ∀ a z,bad a z=false→(B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y)=2*q z) :
    (B.ordinaryEdges-linkCharge D)*(2*anchorSum q) - 2*M*B.damagedRoles bad ≤
      (v:Rat)*(B.uncoloredDegree y+B.sourcePlan (fun _ => 1) y) := by
  let e := fun a : Fin D.jobs.length => (RootedBulk.ordinarySize (S:=B.job a):Rat)
  have h := rat_sum_map_le (List.finRange D.jobs.length)
    (fun a => e a*(2*anchorSum q)-2*M*(e a*(((List.finRange v).filter (bad a)).length:Rat)))
    (fun a => (v:Rat)*(((List.finRange (B.job a).free).map fun i =>
      (localDegree (B.job a) i:Rat)*(B.cell a).root.firstMass (B.cell a).trials y i).sum+
      if 0<(B.job a).fixed then (B.cell a).source.first y else 0))
    (fun a _ => by
      have l := B.local_flux_loss q M qcap a y (bad a) (sym a)
      have qn : 0≤e a := Rat.natCast_nonneg
      have j := Rat.mul_le_mul_of_nonneg_left l (Rat.mul_nonneg qn (by decide : (0:Rat)≤2))
      apply Rat.le_trans _ ((B.cell a).root.degree_ideal (B.cell a).trials y (B.cell a).incident (B.localFlux a y) (fun z => by
        unfold localFlux
        have u := Rat.mul_inv_cancel 2 (by decide)
        simp only [Rat.div_def]
        grind))
      grind)
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_map_scale,rat_sum_map_add] at h
  rw [B.uncolored_jobs]
  unfold sourcePlan
  simp only [Rat.mul_one]
  apply Rat.le_trans _ h
  rw [show (fun a : Fin D.jobs.length => e a*(2*anchorSum q))=
    (fun a => (2*anchorSum q)*e a) from funext (fun a => Rat.mul_comm ..),rat_sum_map_scale]
  have b := B.secondary_total cost valid
  change B.ordinaryEdges ≤ ((List.finRange D.jobs.length).map e).sum+linkCharge D at b
  have t := Rat.mul_le_mul_of_nonneg_left (show B.ordinaryEdges-linkCharge D≤((List.finRange D.jobs.length).map e).sum from by grind)
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) q0)
  unfold damagedRoles
  rw [Rat.mul_comm (B.ordinaryEdges-linkCharge D)]
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)

theorem ordinary_roles_row (a : Fin D.jobs.length) :
    (RootedBulk.ordinarySize (S:=B.job a):Rat)≤((B.job a).rowWeight:Rat) := by
  have e := (B.cell a).root.split_edges.length_eq
  simp only [List.length_append,List.length_map,List.length_finRange] at e
  change (B.job a).inside.length+(B.job a).fixed=(B.job a).graph.edges.length at e
  have w := weighted_free_degree (B.job a) (fun _ => 1)
  simp only [Rat.mul_one] at w
  apply Rat.le_trans (b:=((B.job a).graph.edges.length:Rat))
  · apply Rat.natCast_le_natCast.mpr
    unfold RootedBulk.ordinarySize
    split <;> omega
  apply Rat.le_trans (b:=((List.finRange (B.job a).free).map fun i =>
    (localDegree (B.job a) i:Rat)).sum)
  · have eq := rat_sum_const ((B.job a).graph.edges) 1
    rw [Rat.mul_one] at eq
    rw [w,←eq]
    apply rat_sum_map_le
    intro t m
    have i := edge_free (B.cell a).incident t m
    rw [freeCharge,dite_eq_left i,freeCharge]
    split <;> decide +kernel
  unfold AtomTemplate.rowWeight
  rw [PinColor.cast_sum_nat,List.map_map]
  apply rat_sum_map_le
  intro i _
  simp only [Function.comp_apply,AtomTemplate.siteWeight,Rat.natCast_add,Rat.natCast_ofNat]
  have h := Rat.natCast_nonneg (a:=localDegree (B.job a) i)
  change (localDegree (B.job a) i:Rat)≤1+(localDegree (B.job a) i:Rat)
  grind

theorem damaged_guests_cap (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (S : List (Fin g)) (bad : Fin D.jobs.length→Fin v→Bool)
    (det : ∀ a z,bad a z=true → (B.job a).guest∈S) :
    B.damagedRoles bad≤(S.length:Rat)*(3*(v:Rat)*(v:Rat)) := by
  classical
  unfold damagedRoles
  rw [←all_guests]
  let e := fun a : Fin D.jobs.length => (RootedBulk.ordinarySize (S:=B.job a):Rat)
  let L := (List.finRange g).filter (fun i => decide (i∈S))
  have h := rat_sum_map_le (List.finRange g) (fun i => ((D.atGuest i).map fun a => e a*(((List.finRange v).filter (bad a)).length:Rat)).sum) (fun i =>
    if i∈S then 3*(v:Rat)*(v:Rat) else 0) (fun i _ => by
      by_cases p : i∈S
      · rw [ite_eq_left p]
        have cp := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (R.total_within B.label B.slots B.edges cost i (within i)))
          (Rat.natCast_nonneg (a:=v))
        simp only [Rat.natCast_mul,Rat.natCast_ofNat] at cp
        refine Rat.le_trans ?_ cp
        rw [PinColor.cast_sum_nat,List.map_map,Rat.mul_comm,←rat_sum_map_scale]
        apply rat_sum_map_le
        intro a _
        have bound := Rat.natCast_le_natCast.mpr (List.length_filter_le (p:=bad a) (l:=List.finRange v))
        rw [List.length_finRange] at bound
        have book := B.ordinary_roles_row a
        have j := Rat.mul_le_mul_of_nonneg_left bound (show 0≤e a from Rat.natCast_nonneg)
        have k := Rat.mul_le_mul_of_nonneg_right book (Rat.natCast_nonneg (a:=v))
        rw [Rat.mul_comm (v:Rat)] 
        exact Rat.le_trans j k
      rw [ite_eq_right p]
      apply (show ∀ {a b : Rat},a=b→a≤b from by intro a b e;rw [e];exact Rat.le_refl)
      have z := rat_sum_const (D.atGuest i) 0
      rw [Rat.mul_zero] at z
      apply Eq.trans _ z
      apply congrArg List.sum
      apply List.map_congr_left
      intro a mem
      have eq : (List.finRange v).filter (bad a)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z m
        exact p (B.here mem ▸ det a z (List.mem_filter.mp m).2)
      rw [eq,List.length_nil,Rat.natCast_ofNat,Rat.mul_zero])

  apply Rat.le_trans h
  have eq :
      ((List.finRange g).map fun i => if i∈S then 3*(v:Rat)*(v:Rat) else 0).sum =
        (L.length:Rat)*(3*(v:Rat)*(v:Rat)) := by
    unfold L
    rw [←rat_sum_const, sum_filter_as_ite]
    simp only [decide_eq_true_eq]
  rw [eq]
  apply Rat.mul_le_mul_of_nonneg_right _ (by
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) Rat.natCast_nonneg) Rat.natCast_nonneg)
  apply Rat.natCast_le_natCast.mpr
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter _) 
  intro i m
  exact of_decide_eq_true (List.mem_filter.mp m).2

end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w n a D₀ : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)
    {H : List (HubPlacement v g)} {b M : Rat} {P : LoadProfile v}

theorem uncolored_roster_loss (cost : D.Costed w v limit) (valid : ∀ i,(D i).Sound)
    (within : ∀ i,(F i).order≤v) (y : Fin v)
    (L : RosterJointBook H n a b M P) (degree : ∀ x,(rosterIncidence H (.inl x)).length≤D₀)
    (regular : L.RegularSources) (stock : 0<P.stock)
    (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (src : Fin D.jobs.length→Option (Fin v))
    (owned : ∀ j,src j=none ∨ ∃ h∈H,src j=some h.site ∧ h.guest=(B.job j).guest)
    (laws : ∀ j,(B.cell j).source=L.cutLaw (Nat.zero_lt_of_lt y.isLt) b0 b1 m1 (src j)) :
    (B.ordinaryEdges-linkCharge D)*(2*anchorSum (fun z => L.residual y z/P.stock)) -
      (6/P.stock)*(v:Rat)*(v:Rat)*((a*D₀:Nat):Rat) ≤
      (v:Rat)*(B.uncoloredDegree y+B.sourcePlan (fun _=>1) y) := by
  classical
  let q := fun z => L.residual y z/P.stock
  let bad := fun j (_ : Fin v) => decide ((B.job j).guest∈L.badGuests)
  have p := Rat.le_of_lt (Rat.inv_pos.mpr stock)
  have q0 : 0≤anchorSum q := by
    apply sum_nonneg
    intro z _
    exact Rat.mul_nonneg (Rat.le_trans (Rat.le_of_lt b0) (L.reserve y z).1) p
  have qcap (z) : q z≤P.stock⁻¹ := by
    have h := Rat.mul_le_mul_of_nonneg_right (L.reserve y z).2 p
    rw [Rat.one_mul] at h
    exact h
  have s (j z) (no : bad j z=false) :
      (B.cell j).source.joint (y,z)+(B.cell j).source.joint (z,y)=2*q z := by
    have good : ∀ x,L.allowed (src j) x=true := by
      rcases owned j with h|⟨u,mu,h,eq⟩
      · rw [h]; exact L.normal_all
      rw [h]
      exact L.healthy regular mu _ eq (of_decide_eq_false no)
    rw [laws,(L.cut_law_all _ b0 b1 m1 (src j) good).2.2]
    unfold q
    rw [L.symm (src j) y z]
    have c := Rat.mul_inv_cancel _ (Rat.ne_of_gt stock)
    have t := Rat.mul_inv_cancel (2:Rat) (by decide)
    simp only [Rat.div_def]
    grind
  have e := B.uncolored_defect cost valid y q _ q0 qcap bad s
  have amount := B.damaged_guests_cap cost within L.badGuests bad
    (fun j z e => show _ from of_decide_eq_true e)
  have d : ((L.badGuests.length:Nat):Rat)≤((a*D₀:Nat):Rat) :=
    Rat.natCast_le_natCast.mpr (L.few_bad degree)
  have h := Rat.le_trans amount (Rat.mul_le_mul_of_nonneg_right d
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) Rat.natCast_nonneg) Rat.natCast_nonneg))
  have fee := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (by decide : (0:Rat)≤2) p)
  change (B.ordinaryEdges-linkCharge D)*(2*anchorSum q) - _ ≤ _
  simp only [Rat.div_def] at *
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard
