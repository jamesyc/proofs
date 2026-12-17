module
public import BHPT.SolSignedForkColumn
public import BHPT.TerminalMarkInstall
public import BHPT.AtomDecompBBsurvey

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    (P : BulkPaint v g c) (normal term : Fin c) (i : Fin g) (z : Fin v)
    (f : D.LeafID→Fin v→Rat)

local notation "src" => fun y=> (guestSlotPort i y,normal)
local notation "dst" => fun y (h : y≠z)=> (physicalPort (g:=g) (Edge.ofDistinct y z h),term)

/-- The ordinary coefficient of I(slot): one fixed guest and target,
variable parent host. The terminal physical loop has zero observed
mass and no paint address. -/
noncomputable def ordinarySlotFork : SignedFork v g c v where
  key := Sum.inl
  inj _ _ h := Sum.inl.inj h
  ports y := if h : y≠z then [src y,dst y h] else []
  width y := by split <;> simp
  seen y := by
    intro w m
    by_cases h : y≠z
    · rw [show (if h : y≠z then [src y,dst y h] else [])=[src y,dst y h] from dite_eq_left h] at m
      change w ∈ [.color (guestSlotPort i y) normal,.color (physicalPort (Edge.ofDistinct y z h)) term] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact .inr (congrArg Prod.snd (BulkGauge.slot i y normal)).symm
      · rcases BulkGauge.edge y z h term with e|e
        · exact .inr (congrArg Prod.snd e).symm
        · exact .inl (congrArg Prod.fst e).symm
    · rw [show (if h : y≠z then [src y,dst y h] else [])=[] from dite_eq_right h] at m
      exact False.elim (List.not_mem_nil m)
  weight y := if h : y≠z then (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i*
    P.density (dst y h) else 0

theorem ordinary_slot_clean (home : Fin g→Fin v→Prop) (r : Nat)
    (away : ¬Within (hubIncidence home) (r+r) (.inr i) (.inl z)) :
    ∀ y,BulkGauge.clean ((J.ordinarySlotFork P normal term i z f).ports y) home r := by
  intro y
  change BulkGauge.clean (if h : y≠z then [src y,dst y h] else []) _ _
  split
  next h =>
    change ([.color (guestSlotPort i y) normal,.color (physicalPort (Edge.ofDistinct y z h)) term] :
      List (BulkWire v g c)).Pairwise (BulkWire.Separated home r)
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact BulkGauge.fork (.inl (BulkGauge.slot i y normal)) (BulkGauge.edge y z h term) away
  · exact List.Pairwise.nil

theorem ordinary_slot_valid (lowN : ∀ y,0<P.density (src y))
    (lowT : ∀ y (h : y≠z),0<P.density (dst y h)) :
    ∀ y,BulkGauge.valid P ((J.ordinarySlotFork P normal term i z f).ports y) := by
  intro y p m
  change p∈(if h : y≠z then [src y,dst y h] else []) at m
  split at m
  next h =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact lowN _
    · exact lowT _ h
  · exact False.elim (List.not_mem_nil m)

theorem ordinary_slot_coeff (a : Rat) (a0 : 0<a)
    (lowN : ∀ y,a≤P.density (src y)) (lowT : ∀ y (h : y≠z),0<P.density (dst y h))
    (cap : ∀ u y,Box (f u y) 1) (y : Fin v) :
    let Q := J.ordinarySlotFork P normal term i z f
    Box (Q.weight y*BulkGauge.gain P (Q.ports y)) ((2*a⁻¹)*(v:Rat)⁻¹) := by
  intro Q
  let inv := (v:Rat)⁻¹
  have vI := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have aI := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  by_cases ne : y≠z
  · rw [show Q.weight y*BulkGauge.gain P (Q.ports y)=
        ((v:Rat)⁻¹*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i)*(P.density (src y))⁻¹ by
      change (if h : y≠z then inv*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i*P.density (dst y h) else 0)*
        BulkGauge.gain P (if h : y≠z then [src y,dst y h] else [])=_
      rw [dite_eq_left ne,dite_eq_left ne]
      have e := Rat.mul_inv_cancel (P.density (dst y ne)) (Rat.ne_of_gt (lowT y ne))
      change inv*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i*P.density (dst y ne)*
        ((P.density (src y))⁻¹*((P.density (dst y ne))⁻¹*1))=_
      rw [Rat.mul_one]
      grind]
    have num := J.parent_census_cap J.ordinaryOwner (fun u=>f u y) (fun u=>cap u y) y i
    have h0 : 0<P.density (src y) := by have z := lowN y; grind
    have hi := Rat.le_of_lt (Rat.inv_pos.mpr h0)
    have le : (P.density (src y))⁻¹≤a⁻¹ := by
      apply Rat.le_of_mul_le_mul_right _ h0
      rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt h0)]
      have h := Rat.mul_le_mul_of_nonneg_left (lowN y) aI
      rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt a0)] at h
    have h1 : Box (P.density (src y))⁻¹ a⁻¹ := ⟨by grind,le⟩
    have h2 : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
    exact ((h2.mul num).mul h1).weaken (by grind)
  · change Box ((if h : y≠z then inv*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i*P.density (dst y h) else 0)*
      BulkGauge.gain P (if h : y≠z then [src y,dst y h] else [])) _
    rw [dite_eq_right ne,Rat.zero_mul]
    have nn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) aI) vI
    exact ⟨by grind,nn⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook
