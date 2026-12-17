module
public import BHPT.PathProgramInventory
public import BHPT.PathCaseBRelativeRead
public import BHPT.PathCFullMarginal

@[expose] public section
namespace BHPT.PathCase.RawThin
open BHPT.SmallCore BHPT.Coins BHPT.Nibble BHPT.AtomPrep BHPT.AtomPrep.PinMerge Engine StageG StageG.CPanel
variable {v g c : Nat}
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}
  {L' : LeafRoster v g} {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
  {d η : Rat} {w : Fin g→Rat}

structure BPrices (h : P3Outer L excluded Q P X δ p ρ s k)
    (R : LeafRoster.BReceipt (L:=L') (H:=H) pnd PC f)
    (d : Rat) (w : Fin g→Rat) (η : Rat) where
  v0 : 0<v
  r : Nat
  u : Nat
  hcol : Nat
  GC : Nat
  ea : ∀ x,edits (List.finRange v) (AdjBit (rawGraph (raw h.tape)) x) (AdjBit H x)≤r
  sa : ∀ i,edits (List.finRange v) (rawAllowed (raw h.tape) i) (L'.allowed i)≤u
  col : ∀ (J : List (Fin g)), J.Nodup→∀ x,
      edits J (fun i=>rawAllowed (raw h.tape) i x) (fun i=>L'.allowed i x)≤hcol
  gc : ∀ i,L'.guestCount i≤GC
  p0 : 0≤p ∧ p≤1
  p1 : 0≤d ∧ d≤1
  s0 : ∀ i,0≤s i ∧ s i≤1
  s1 : ∀ i,0≤w i ∧ w i≤1
  η0 : 0≤η
  pg : Box (p-d) η
  sg : ∀ i,Box (s i-w i) η

namespace BPrices
variable {h : P3Outer L excluded Q P X δ p ρ s k}
    {R : LeafRoster.BReceipt (L:=L') (H:=H) pnd PC f}
    (F : BPrices h R d w η)

def edit : Nat := max (F.r+(PC+f+1)) (max (F.u+F.GC) (F.hcol+(PC+f+1)))

def fee : Rat := (9*η+δ)*(v:Rat)+9+(9*F.edit:Nat)

private theorem price {a b e m x : Rat}
    (N : Nat) (tilt : Box (a-b) e) (read : (a-δ)*(N:Rat)-m≤x ∧ x≤(a+δ)*(N:Rat)+m)
    (bound : e*(N:Rat)+δ*(N:Rat)+m≤η) : Near x (b*(N:Rat)) η := by
  have lo := Rat.mul_le_mul_of_nonneg_right tilt.1 (Rat.natCast_nonneg (a:=N))
  have hi := Rat.mul_le_mul_of_nonneg_right tilt.2 (Rat.natCast_nonneg (a:=N))
  simp only [Rat.sub_eq_add_neg,Rat.neg_mul,Rat.add_mul] at lo hi read
  constructor <;> grind only

theorem star (S : RawStar v g) (mem : RawQuery.neighbors S∈Q)
    (size : S.centers.length+S.flags.length≤9) :
    Near (S.physicalCount R.residual R.free:Rat)
      ((d^S.centers.length*(S.flags.map fun a => prescribedWeight (w a.1) (some a.2)).prod)*(v:Rat)) F.fee := by
  have h' := h.B_rows_trimmed R F.v0 F.r F.u F.GC F.ea F.sa F.gc S mem
  refine price v (S.tilt_to_nominal p d s w η F.v0 F.p0 F.p1 F.s0 F.s1 F.pg F.sg) h' ?_
  have b : S.centers.length*(F.r+(PC+f+1))+S.flags.length*(F.u+F.GC)≤9*F.edit := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right F.edit size)
    rw [Nat.add_mul]
    unfold edit
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
      (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  have h1 := Rat.natCast_le_natCast.mpr b
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) F.η0)
    (Rat.natCast_nonneg (a:=v))
  have h3 := Rat.natCast_le_natCast.mpr (show S.centers.length≤9 by omega)
  rw [Rat.natCast_ofNat] at h2 h3
  unfold fee
  rw [Rat.add_mul,Rat.mul_assoc _ ((v:Rat)⁻¹), Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr F.v0)),
    Rat.mul_one,Rat.add_mul]
  grind only

theorem columns (J : List (Fin g)) (nd : J.Nodup) (card : J.length≤v)
    (Y : List (Fin v)) (yd : Y.Nodup) (yl : Y.length≤8)
    (mem : RawQuery.column (RawColumn.allSeats J nd Y yd) ∈ Q)
    {u t : Rat} (sJ : ∀ i∈J,s i=t) (wJ : ∀ i∈J,w i=u) :
    Near (J.countP (fun i=>Y.all (R.free i)):Rat) (u^Y.length*(J.length:Rat)) F.fee := by
  let C := RawColumn.allSeats J nd Y yd
  have actual : C.physicalCount R.free=J.countP (fun i=>Y.all (R.free i)) := by
    apply List.countP_congr
    intro i _
    rw [C.condition_true]
    simp [C,RawColumn.allSeats]
  have forecast : C.forecast s=(t^Y.length*(J.length:Rat))*(v:Rat)⁻¹ := by
    simp only [C,RawColumn.forecast,RawColumn.allSeats,List.map_map,Function.comp_def,
      prescribedWeight,product_constant]
    rw [List.map_congr_left (g:=fun _=>(v:Rat)⁻¹*t^Y.length) (fun i m=>by rw [sJ i m]),rat_sum_const]
    rw [←Rat.mul_assoc, Rat.mul_comm _ (t^Y.length), ←Rat.mul_assoc]
  have h' := h.B_columns_trimmed R F.v0 F.hcol C (F.col J nd) mem
  change Near ((J.countP _):Rat) _ _
  rw [←actual]
  have hc := Rat.natCast_le_natCast.mpr card
  have vR := Rat.natCast_pos.mpr F.v0
  have hi : (u^Y.length*(J.length:Rat))*(v:Rat)⁻¹*(v:Rat) = u^Y.length*(J.length:Rat) := by
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt vR),Rat.mul_one]
  rw [←hi]
  have tilt : Box (C.forecast s-(u^Y.length*(J.length:Rat))*(v:Rat)⁻¹) (9*η) := by
    rw [forecast]
    by_cases e : J=[]
    · rw [e]
      have e0 := Rat.mul_nonneg (by decide : (0:Rat)≤9) F.η0
      simp only [List.length_nil,Rat.natCast_ofNat,Rat.mul_zero,Rat.zero_mul,Rat.sub_self,Box]
      exact ⟨by grind only,e0⟩
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil J e
    have ta := F.s0 i
    have ua := F.s1 i
    have gap := F.sg i
    rw [sJ i m] at ta gap
    rw [wJ i m] at ua gap
    have diff := (unit_product_drift Y (fun _=>t) (fun _=>u) η (fun _ _=>ta)
      (fun _ _=>ua) (fun _ _=>gap)).2.2
    rw [product_constant,product_constant] at diff
    have frac : Box ((J.length:Rat)*(v:Rat)⁻¹) 1 := by
      have l := Rat.mul_nonneg (Rat.natCast_nonneg (a:=J.length)) (Rat.le_of_lt (Rat.inv_pos.mpr vR))
      have h' := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (Rat.inv_pos.mpr vR))
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt vR)] at h'
      exact ⟨by grind only,h'⟩
    have e1 := diff.mul frac
    rw [Rat.mul_one,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,←Rat.mul_assoc,←Rat.mul_assoc] at e1
    have l := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show Y.length≤9 by omega)) F.η0
    rw [Rat.natCast_ofNat] at l
    unfold Box at e1 ⊢
    grind only
  refine price v tilt h' ?_
  have b : C.flags.length*(F.hcol+(PC+f+1))≤9*F.edit := by
    rw [show C.flags.length=Y.length by simp [C,RawColumn.allSeats]]
    exact Nat.mul_le_mul (by omega)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have bound := Rat.natCast_le_natCast.mpr b
  unfold fee
  rw [Rat.add_mul]
  grind only

end BPrices
end BHPT.PathCase.RawThin
