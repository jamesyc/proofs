module
public import BHPT.AtomBulkFinishCharges

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j M K : Nat} {S : Fin j → AtomTemplate v g}
    {T U : List (AtomChoice S)} {A : State (atomChoiceHypergraph T)}

/-- Three linear watch shapes and their signed pointwise minorants stay under
control even after buying every missing assignment from the backup table. -/
inductive BulkMeter (S : Fin j → AtomTemplate v g) (C : Rat) : BulkWatch S → Prop
  | row (L : List (Fin g × Fin v)) (nd : L.Nodup)
      (mark : BulkMark S) (w : Fin g → Fin v → Rat)
      (b : ∀ z∈L,Box (w z.1 z.2) C) (i : Fin g) (r : ∀ z∈L,z.1=i) :
      BulkMeter S C (slotWatch L nd mark w)
  | column (L : List (Fin g × Fin v)) (nd : L.Nodup)
      (mark : BulkMark S) (w : Fin g → Fin v → Rat)
      (b : ∀ z∈L,Box (w z.1 z.2) C) (y : Fin v) (r : ∀ z∈L,z.2=y) :
      BulkMeter S C (slotWatch L nd mark w)
  | star (L : List (Edge v)) (nd : L.Nodup)
      (w : Edge v → Rat) (b : ∀ z∈L,Box (w z) C) (x : Fin v)
      (r : ∀ e∈L,backupTouches e x=true) : BulkMeter S C (edgeWatch S L nd w)

  /-- A fixed finite token-by-candidate array.  It has the same sites
  as the charged watch, and that watch bounds it for every candidate,
  *before* knowing either which matching or which repairs will be used. -/
  | flexible (W reference : BulkWatch S) (tariff : BulkMeter S C reference)
      (same : W.sites=reference.sites)
      (dominated : ∀ x∈W.sites, ∀ t : AtomChoice S, Box (W.coeff x t) (reference.coeff x t)) :
      BulkMeter S C W

private theorem watch_box {α : Type} (L : List α) (f g : α→Rat)
    (h : ∀ a∈L,Box (f a) (g a)) : Box (L.map f).sum (L.map g).sum := by
  induction L with
  | nil => change Box 0 0;constructor <;> decide
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (h a (by simp)).add (ih (fun b m => h b (List.mem_cons_of_mem _ m)))

theorem BulkWatch.cost_minorant {W reference : BulkWatch S} (same : W.sites=reference.sites)
    (dominated : ∀ x∈W.sites, ∀ t : AtomChoice S, Box (W.coeff x t) (reference.coeff x t))
    (P : List (AtomChoice S)) : Box (W.cost P) (reference.cost P) := by
  apply watch_box
  intro t _
  rw [perTuple,perTuple,←same]
  apply watch_box
  intro x m
  split
  · exact dominated x m t
  constructor <;> decide

theorem BulkMeter.bounded {C : Rat} {W : BulkWatch S}
    (meter : BulkMeter S C W) (C0 : 0≤C) : W.bounded C := by
  induction meter with
  | row L nd mark w b _ _ => exact slotWatch_bounded L nd mark w C C0 b
  | column L nd mark w b _ _ => exact slotWatch_bounded L nd mark w C C0 b
  | star L nd w b _ _ => exact edgeWatch_bounded S L nd w C b
  | flexible W V _ same dominated ih =>
    exact fun x m t => (dominated x m t).weaken (ih x (same ▸ m) t).2

theorem BulkMeter.charge {D μ C : Rat} {W : BulkWatch S}
    (meter : BulkMeter S C W) (plan : BulkReserve T U K D μ) (R : BulkReceipt T U A M)
    (rank : ∀ a,(S a).free≤K) (C0 : 0≤C) :
    Box (W.cost R.repair.paid) ((((K+3)*M:Nat):Rat)*C) := by
  induction meter with
  | row L nd mark w b i r =>
    have le : M*K ≤ (K+3)*M := by rw [Nat.mul_comm M]; exact Nat.mul_le_mul_right _ (by omega)
    exact (R.repairRow rank L nd mark w C C0 b i r).weaken
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) C0)
  | column L nd mark w b y r =>
    have le : M ≤ (K+3)*M := by simpa using Nat.mul_le_mul_right M (show 1≤K+3 by omega)
    exact (R.repairColumn L nd mark w C C0 b y r).weaken
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) C0)
  | star L nd w b x r => exact R.repairStar plan L nd w C C0 b x r
  | flexible W V _ same dominated ih =>
    exact (BulkWatch.cost_minorant same dominated _).weaken ih.2

/-- The atom miss fraction is chosen *quadratically smaller* than
the reserve host cap. This is what pays the total, not just the
row/column, condition in the backup argument. -/
def bulkHostFraction (K : Nat) (D μ C ε : Rat) : Rat :=
  (2+100*((K:Rat)+1)*(2*(K:Rat)+(K:Rat)*K)*(D/μ)+(1+((K:Rat)+3)*C)/ε)⁻¹
def bulkTolerance (ρ : Rat) := ρ*ρ/4

def bulkReserveFloor (ρ : Rat) : Nat := 1+(2/ρ).ceil.toNat

theorem bulkHostFraction_spec (K : Nat) (D μ C ε : Rat) (D0 : 0≤D)
    (μ0 : 0<μ) (C0 : 0≤C) (ε0 : 0<ε) :
    let ρ := bulkHostFraction K D μ C ε
    0<ρ ∧ ρ≤1 ∧ 0<bulkTolerance ρ ∧ bulkTolerance ρ≤ρ ∧
    ρ*(2*(K:Rat)*(D/μ))≤1/(100*((K:Rat)+1)) ∧
    (ρ*ρ)*((K:Rat)*K*(D/μ))≤1/(100*((K:Rat)+1)) ∧
    bulkTolerance ρ+((K:Rat)+3)*ρ*C≤ε := by
  let k := (K:Rat)
  let h := 100*(k+1)
  let b := D/μ
  let p := 2*k*b
  let q := k*k*b
  let t := 1+(k+3)*C
  let d := 2+h*(p+q)+t/ε
  let r := d⁻¹
  have k0 : 0≤k := Rat.natCast_nonneg
  have h0 : 0<h := by unfold h; grind
  have b0 : 0≤b := Rat.mul_nonneg D0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
  have p0 : 0≤p := Rat.mul_nonneg (by grind) b0
  have q0 : 0≤q := Rat.mul_nonneg (Rat.mul_nonneg k0 k0) b0
  have t0 : 0≤t := by have ht := Rat.mul_nonneg (show 0≤k+3 by grind) C0; unfold t; grind
  have u0 : 0≤t/ε := Rat.mul_nonneg t0 (Rat.le_of_lt (Rat.inv_pos.mpr ε0))
  have hp := Rat.mul_nonneg (Rat.le_of_lt h0) p0
  have hq := Rat.mul_nonneg (Rat.le_of_lt h0) q0
  have d1 : 1≤d := by unfold d; grind
  have r0 : 0<r := Rat.inv_pos.mpr (by grind)
  have cancel : r*d=1 := Rat.inv_mul_cancel _ (by grind)
  have small {a : Rat} (a0 : a≤d) : r*a≤1 := by
    rw [←cancel]
    exact Rat.mul_le_mul_of_nonneg_left a0 (Rat.le_of_lt r0)
  have r1 : r≤1 := by simpa using small d1
  have rr : r*r≤r := by
    simpa using Rat.mul_le_mul_of_nonneg_left r1 (Rat.le_of_lt r0)
  have e : bulkHostFraction K D μ C ε = r := by
    unfold bulkHostFraction r d t h q p b k
    congr 1
    grind
  rw [e]
  have η0 : 0<bulkTolerance r := Rat.mul_pos (Rat.mul_pos r0 r0) (Rat.inv_pos.mpr (by decide))
  have η1 : bulkTolerance r≤r := by unfold bulkTolerance; grind
  refine ⟨r0,r1,η0,η1,?_,?_,?_⟩
  · have x := small (a := h*p) (by unfold d; grind)
    have y := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt (Rat.inv_pos.mpr h0))
    have z := Rat.mul_inv_cancel h (by grind)
    change r*p≤1/h
    grind
  · have x := small (a := h*q) (by unfold d; grind)
    have y := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt (Rat.inv_pos.mpr h0))
    have z := Rat.mul_inv_cancel h (by grind)
    have w := Rat.mul_le_mul_of_nonneg_right rr q0
    change r*r*q≤1/h
    refine Rat.le_trans w ?_
    grind
  · have x := small (a := t/ε) (by unfold d; grind)
    have y := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt ε0)
    rw [Rat.mul_assoc, Rat.div_mul_cancel (by grind),Rat.one_mul] at y
    unfold t k at y
    grind

theorem bulkReserveFloor_spec (K : Nat) (D μ C ε : Rat) (D0 : 0≤D)
    (μ0 : 0<μ) (C0 : 0≤C) (ε0 : 0<ε) (v g : Nat)
    (vv : bulkReserveFloor (bulkHostFraction K D μ C ε) ≤ v) (gv : g≤2*v) :
    let ρ := bulkHostFraction K D μ C ε
    let η := bulkTolerance ρ
    let M := PinColor.copiesAt v ρ
    0<M ∧ η*(v:Rat)≤(M:Rat) ∧ (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat) ∧
    (M:Rat)*bulkOnePrice v K D μ ≤ 1/(100*((K:Rat)+1)) ∧
    (M:Rat)*(M:Rat)*bulkTwoPrice v K D μ ≤ 1/(100*((K:Rat)+1)) ∧
    η*(v:Rat)+((((K+3)*M:Nat):Rat)*C)≤ε*(v:Rat) := by
  let r := bulkHostFraction K D μ C ε
  let n := (v:Rat)
  let m := (PinColor.copiesAt v r : Rat)
  let η := bulkTolerance r
  obtain ⟨r0,r1,η0,_,one,two,pay⟩ := bulkHostFraction_spec K D μ C ε D0 μ0 C0 ε0
  change bulkReserveFloor r ≤ v at vv
  unfold bulkReserveFloor at vv
  have n0 : 0<n := Rat.natCast_pos.mpr (by omega)
  have h : 2/r≤n := by
    have a := Rat.le_ceil (x := 2/r)
    have b : (2/r).ceil ≤ (v:Int) := by omega
    exact Rat.le_trans a (by unfold n; rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]; exact b)
  have nr : 2≤n*r := by
    have a := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt r0)
    rwa [Rat.div_mul_cancel (by grind)] at a
  have lo : n*r<m+1 := PinColor.copy_floor_upper (Rat.le_of_lt r0)
  have hi : m≤n*r := PinColor.copy_floor_lower (Rat.le_of_lt r0)
  have m0 : 0<m := by grind
  have twice : n*r≤2*m := by grind
  have ηr : 2*η ≤ r := by
    have k := Rat.mul_le_mul_of_nonneg_left r1 (Rat.le_of_lt r0)
    unfold η bulkTolerance
    grind
  have n00 : 0≤n := Rat.le_of_lt n0
  have m00 : 0≤m := Rat.le_of_lt m0
  have b0 : 0≤D/μ := Rat.mul_nonneg D0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
  have a0 : 0≤n*r := Rat.mul_nonneg n00 (Rat.le_of_lt r0)
  refine ⟨Rat.natCast_pos.mp m0,?_,?_,?_,?_,?_⟩
  · have a := Rat.mul_le_mul_of_nonneg_left ηr n00
    change η*n≤m
    grind
  · have b : (g:Rat)≤2*n := by
      simpa only [n,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr gv
    have c := Rat.mul_le_mul_of_nonneg_right b (Rat.mul_nonneg (Rat.le_of_lt η0) n00)
    have e := Rat.mul_le_mul_of_nonneg_left twice a0
    have f := Rat.mul_le_mul_of_nonneg_right twice m00
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    change (g:Rat)*(bulkTolerance r*n)≤2*m*m
    change (g:Rat)*(bulkTolerance r*n)≤2*n*(bulkTolerance r*n) at c
    refine Rat.le_trans c ?_
    unfold bulkTolerance
    grind
  · have n1 : n≠0 := by grind
    have q := Rat.div_mul_cancel (a := D/μ) n1
    have h0 : 0≤((2*K:Nat):Rat)*((D/μ)/n) := Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg b0 (Rat.le_of_lt (Rat.inv_pos.mpr n0)))
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi h0) ?_
    unfold bulkOnePrice
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    change r*(2*(K:Rat)*(D/μ))≤_ at one
    grind
  · have vn : n*n≠0 := Rat.ne_of_gt (Rat.mul_pos n0 n0)
    have q := Rat.div_mul_cancel (a := D/μ) vn
    have h0 : 0≤((K*K:Nat):Rat)*((D/μ)/(n*n)) := Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg b0 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos n0 n0))))
    have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi m00)
      (Rat.mul_le_mul_of_nonneg_right hi a0)
    unfold bulkTwoPrice
    rw [Rat.natCast_mul v v]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right t h0) ?_
    rw [Rat.natCast_mul]
    change (r*r)*((K:Rat)*K*(D/μ))≤_ at two
    grind
  · have p := Rat.mul_le_mul_of_nonneg_right pay n00
    have k0 : 0≤(K:Rat) := Rat.natCast_nonneg
    have b := Rat.mul_le_mul_of_nonneg_right hi
      (Rat.mul_nonneg (show 0≤(K:Rat)+3 by grind) C0)
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    change bulkTolerance r*n+((K:Rat)+3)*m*C≤ε*n
    change (bulkTolerance r+((K:Rat)+3)*r*C)*n≤_ at p
    grind

def bulkCertifiedCutoff (K degreePower : Nat) (P Q C D μ ε : Rat) : Nat :=
  let ρ := bulkHostFraction K D μ C ε
  max (bulkReserveFloor ρ) (bulkCutoff K degreePower P Q C (bulkTolerance ρ))

/-- Shared simultaneous realization on the actual selected list after
all backup repairs. No lower bound on the absolute mass of the reserve
table is required beyond the parameter μ>0. Only ε is chosen by the
caller: the miss cap, repair capacities and matching threshold are
computed from the displayed parameters, independently of the input. -/
theorem choose_metered_bulk (K degreePower : Nat) (P Q C D μ ε : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (D0 : 0≤D) (μ0 : 0<μ) (ε0 : 0<ε) :
    ∀ v≥bulkCertifiedCutoff K degreePower P Q C D μ ε,∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (L : List (BulkWatch S)) (_nonnegative : ∀ f,0≤w f)
      (_stock : ∀ a,0<atomRawMass T a w)
      (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g, (count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_meter : ∀ W∈L,BulkMeter S C W) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_guests : g≤2*v) (_many : bulkDimension T (normalizedAtomWeight T w) K L ≤ v^degreePower)
      (U : List (AtomChoice S)) (_plan : BulkReserve T U K D μ),
      ∃ A : State (atomChoiceHypergraph T),
      ∃ R : BulkReceipt T U A (PinColor.copiesAt v (bulkHostFraction K D μ C ε)),
      ∀ W∈L, Box (W.cost R.paid.choices - W.mean T (normalizedAtomWeight T w)) (ε*(v:Rat)) := by
  intro v vv g j S T w L w0 stock rank individual degrees pairs size meter width guests many U plan
  let ρ := bulkHostFraction K D μ C ε
  let η := bulkTolerance ρ
  let M := PinColor.copiesAt v ρ
  have C0 : 0≤C := by grind
  have η0 : 0<η := (bulkHostFraction_spec K D μ C ε D0 μ0 C0 ε0).2.2.1
  obtain ⟨floorV,matchingV⟩ := Nat.max_le.mp vv
  obtain ⟨M0,linear,square,one,two,total⟩ :=
    bulkReserveFloor_spec K D μ C ε D0 μ0 C0 ε0 v g floorV guests
  obtain ⟨A,R,measured⟩ := choose_watched_bulk_explicit K degreePower P Q C η P0 Q0 C1 η0
    v matchingV S T w L w0 stock rank individual degrees pairs size
    (fun W h => (meter W h).bounded C0) width many U D μ plan D0 μ0 M M0 linear square one two
  exact ⟨A,R,fun W h => ((measured W h).2 _ ((meter W h).charge plan R rank C0)).weaken total⟩

end BHPT.AtomPrep
