module
public import BHPT.PathProgramPriorRead
public import BHPT.PathCaseAPrePinIncoming

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Ord" => SColorScale.ink.ordinaryEdge
local notation "Offer" => (A.offer c0 B T)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "H" => (primaryMax c)
local notation "C₀" => (6*prepCoeff w K)

theorem prior_pin_cap (h : HubPlacement N g) (hm : h∈A.X.hub) : h.pins≤N := by
  apply Nat.le_trans _ (A.frame.hosts h.site)
  unfold hostPinLoad
  have q : h.pins∈A.X.hub.map (fun x=>if x.site=h.site then x.pins else 0) :=
    List.mem_map.mpr ⟨h,hm,by simp⟩
  obtain ⟨L,R,z⟩ := List.append_of_mem q
  rw [z,List.sum_append,List.sum_cons]
  omega

theorem prior_incoming_geometry :
    let z := C₀*((N).log2.log2+1)^10
    D₀+1≤2^z ∧ A.X.bound.radius≤z ∧ A.J.pin.exceptional.length*D₀≤2^z ∧
    (∀ y,(oldNeighbors A.X.skeletonEdges y).length≤2^z) ∧
    (∀ y,(PinColumnGuard.skeletonRows A.X.occupied y).length≤2^z) := by
  intro target
  let z := prepLevel w K N
  let q := 2^z
  have h : 0<z := A.frame.guard.pos
  have q2 : 2≤q := by simpa [q] using Nat.pow_le_pow_right (n:=2) (by decide) h
  have deg : D₀+1≤q := A.frame.guard.degree
  have cap : A.X.columnCap≤q := A.frame.guard.column
  have rare : A.J.pin.exceptional.length≤q := Nat.le_trans A.J.pin.exceptional_bound A.frame.guard.rare
  have rad : A.X.bound.radius≤z := A.frame.guard.rad
  have sk : pathSkeleton w K N≤q+1 := by
    have u := A.frame.guard.hub
    change skeletonPerGuest N w K+7≤q at u
    unfold pathSkeleton
    unfold skeletonPerGuest at u
    omega
  have eq : target=6*z := by
    unfold target z prepLevel mergeLogDepth
    exact Nat.mul_assoc ..
  have exp : q^4≤2^target := by
    unfold q
    rw [eq,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q4 (i : Nat) (p : i≤4) : q^i≤2^target :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) p) exp
  have v := Nat.mul_le_mul cap sk
  have degree : pathOld w K N A.X.columnCap≤q^4 := by
    unfold pathOld
    have e := Nat.mul_le_mul_left q q2
    have e' := Nat.mul_le_mul_left (q*q) q2
    have e'' := Nat.mul_le_mul_left (q*q*q) q2
    rw [Nat.mul_add,Nat.mul_one] at v
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two]
    omega
  have d := Nat.le_trans degree exp
  have f := A.path_initial_degree
  have hD : D₀≤q := by omega
  refine ⟨Nat.le_trans deg (by simpa [Nat.pow_one] using q4 1 (by decide)),?_,?_,
    fun x=>Nat.le_trans (f.1 x) d,fun x=>Nat.le_trans (f.2 x) d⟩
  · rw [eq];omega
  · exact Nat.le_trans (Nat.mul_le_mul rare hD) (by simpa [Nat.pow_two] using q4 2 (by decide))

theorem prior_incoming_bound (prices : PathPrices U n a ζ G) (M : BulkSelection (A.offer c0 B T))
    (old : M.old=A.X.skeletonEdges) (occupied : M.sk=A.X.occupied)
    (rare : M.Z=A.J.pin.exceptional) (radius : M.radius=A.X.bound.radius)
    (margin : M.ζ=G.ζ) (z0 : 0<ζ) (ep : 0<ε) (ps : π≤ζ)
    (δ : Rat) (δ0 : 0≤δ)
    (toll : 3*δ+(T.bulkPaint A.Z.steps B.scale).bank.scale*(primaryMax c)*A.Z.loss+
      ζ*(primaryMax c+1/2)≤ε) (y : Fin N) :
    let η := 3*δ+((Offer).incomingColumn D₀ A.incidence Ord y).cost Paint*A.Z.loss
    let fee := M.pathIncomingFee D₀ y η H (H*(N:Rat))
    0≤fee ∧ (0<(Offer).incomingTarget ε y→
      ((Offer).incomingTarget ε y:Rat)+ε*(N:Rat)+fee≤(Offer).incomingIdeal y) := by
  have ho := (primary_floor_ranges c0).2.2.2.2.2.2
  have shape : 0<C₀ := by unfold prepCoeff scaffoldMultiplier terminalScaffoldCoefficient; omega
  have rz : M.ζ=ζ := margin.trans prices.zeta
  have bit := A.frame.tape.bit
  have m := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right ps (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))) (Rat.natCast_nonneg (a:=2^A.Z.steps))
  have b : ((D₀:Nat):Rat)≤M.ζ/4*((2^(Paint).rounds:Nat):Rat) := by
    rw [rz]
    exact Rat.le_trans bit m
  have guard := A.frame.tape.incoming.guard
  have guard' : bulkGuardCutoff (5*C₀^2) (2*10) H M.ζ≤N := rz.symm ▸ guard
  have geom := A.prior_incoming_geometry
  rw [←old,←occupied,←rare,←radius] at geom
  exact M.path_incoming_canonical_margin D₀ A.incidence Ord D₀ C₀ 10 shape H δ A.Z.loss ε
    (by grind only) (rz.symm ▸ z0) δ0 A.Z.loss_pos ep A.frame.hosts A.frame.low b
    guard' geom (rz.symm ▸ toll) A.frame.tape.incoming.integral y

end BHPT.AtomPrep.Parity.PathOpening
