module
public import BHPT.PhysicalHubInvoice

@[expose] public section

/-! Nonbinary lower tails on ordered pin fibres.  Each fibre has
a load between zero and b; a chord and rational exponentiation pay
its lower deviation using b times the drift, not the squared maximum
for every fibre.  The split used below is only of a scalar product
bound; no new draw or coupling of the pins is made. -/
namespace BHPT.AtomPrep.PinSample
open Coins Nibble Binary TerminalMoments FamilyAnchorState.NativeAnchorRun
variable {α : Type} [DecidableEq α]

private theorem pow_add_inv (x : Rat) (x0 : 0<x) (i j : Nat) :
    x^(i+j)=x^i*x^j := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt x0),
    Rat.zpow_natCast,Rat.zpow_natCast]

private theorem pow_mul_inv (x : Rat) (x0 : 0<x) (i j : Nat) :
    x^(i*j)=(x^i)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,pow_add_inv _ x0,ih,Rat.pow_succ]

theorem tilt_scaled (k b m : Nat) (k0 : 0<k) (b0 : 0<b) (m0 : 0<m) :
    lowerBase k (b*m)^b=lowerBase (k*b) m := by
  let x : Rat := 1+((k*(b*m):Nat):Rat)⁻¹
  have x0 : 0<x := by
    have h := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos k0 (Nat.mul_pos b0 m0)))
    unfold x; grind only
  have eq : ∀ i:Nat, x⁻¹^i=(x^i)⁻¹ := by
    intro i
    induction i with
    | zero => simp; simpa using Rat.mul_inv_cancel (1:Rat) (by decide : (1:Rat)≠0) |>.symm
    | succ i ih =>
      rw [Rat.pow_succ,Rat.pow_succ,ih,Rat.inv_mul_rev,Rat.mul_comm]
  rw [lowerBase,lowerBase,Nat.mul_assoc k b m]
  change ((x^k)⁻¹)^b=(x^(k*b))⁻¹
  rw [←eq,←eq,pow_mul_inv _ (Rat.inv_pos.mpr x0)]

private theorem ratio_bounds (q : Rat) (q0 : 0<q) (q1 : q≤1) (j : Nat) :
    (j:Rat)*q^j*(1-q)≤1-q^j ∧ 1-q^j≤(j:Rat)*(1-q) := by
  induction j with
  | zero => simp <;> grind
  | succ j ih =>
    have good : 0≤1-q := by grind only
    have p := Rat.pow_nonneg (Rat.le_of_lt q0) (n:=j)
    have up := Rat.mul_le_mul_of_nonneg_right
      (rat_pow_le_one (Rat.le_of_lt q0) q1 j) good
    have bet := Rat.mul_le_mul_of_nonneg_left q1 (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=j)) p) good)
    have d := Rat.mul_le_mul_of_nonneg_left q1 (Rat.mul_nonneg p good)
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    grind only

/-- Exact discrete convex chord on [0,b]. No coupling or fake
independent replicas are needed for the nonbinary site score. -/
theorem tilted_chord (q : Rat) (q0 : 0<q) (q1 : q≤1)
    {j b : Nat} (b0 : 0<b) (jb : j≤b) :
    q^j ≤ 1+(q^b-1)*((b:Rat)⁻¹*(j:Rat)) := by
  have bp := Rat.natCast_pos.mpr b0
  have r := Rat.mul_le_mul_of_nonneg_left (ratio_bounds q q0 q1 j).1
    (Rat.natCast_nonneg (a:=b-j))
  have t := Rat.mul_le_mul_of_nonneg_left (ratio_bounds q q0 q1 (b-j)).2
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=j)) (Rat.pow_nonneg (Rat.le_of_lt q0) (n:=j)))
  have k : (b:Rat)*q^j≤(b:Rat)+(q^b-1)*(j:Rat) := by
    conv => rhs; rw [←Nat.add_sub_of_le jb,pow_add_inv _ q0,Rat.natCast_add]
    conv => lhs; rw [←Nat.add_sub_of_le jb,Rat.natCast_add]
    grind only
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt bp)
  apply Rat.le_of_mul_le_mul_left _ bp
  grind only


def chordRate (b : Nat) (f : FibreScore α) : Rat := (b:Rat)⁻¹*f.mean

theorem chord_range (b : Nat) (b0 : 0<b) (f : FibreScore α)
    (lim : ∀ L,f.1.Legal L→f.2 L≤b) :
    0≤chordRate b f ∧ chordRate b f≤1 := by
  have bp := Rat.natCast_pos.mpr b0
  have lo : 0≤f.mean := by
    unfold FibreScore.mean
    rw [←uniform_const f.1.bank f.1.need 0]
    exact uniform_mono f.1.distinct f.1.enough fun _ _ _ _=>Rat.natCast_nonneg
  have hi : f.mean≤(b:Rat) := by
    unfold FibreScore.mean
    rw [←uniform_const f.1.bank f.1.need (b:Rat)]
    exact uniform_mono f.1.distinct f.1.enough fun L l d u=>
      Rat.natCast_le_natCast.mpr (lim L ⟨l,d,u⟩)
  have pos := Rat.le_of_lt (Rat.inv_pos.mpr bp)
  have ub := Rat.mul_le_mul_of_nonneg_left hi pos
  rw [Rat.mul_comm _ (b:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt bp)] at ub
  exact ⟨Rat.mul_nonneg pos lo,ub⟩

private theorem chord_product (S : List (FibreScore α)) {q : Rat} (q0 : 0<q)
    (q1 : q≤1) {b : Nat} (b0 : 0<b) (lim : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤b) :
    let p := (S.map (fun f => takeMean f.1.bank f.1.need (fun L => q^(f.2 L)))).prod
    0≤p ∧ p≤(S.map (fun f=>1+(q^b-1)*chordRate b f)).prod := by
  induction S with
  | nil => simp <;> decide
  | cons f S ih =>
    have t := ih fun g hg =>lim g (List.mem_cons_of_mem _ hg)
    have lo : 0≤takeMean f.1.bank f.1.need (fun L=>q^(f.2 L)) := by
      rw [←uniform_const f.1.bank f.1.need 0]
      exact uniform_mono f.1.distinct f.1.enough fun _ _ _ _=>Rat.pow_nonneg (Rat.le_of_lt q0)
    have hi : takeMean f.1.bank f.1.need (fun L=>q^(f.2 L))≤
        takeMean f.1.bank f.1.need (fun L=>1+(q^b-1)*((b:Rat)⁻¹*(f.2 L:Rat))) :=
      uniform_mono f.1.distinct f.1.enough fun L l d u =>
        tilted_chord q q0 q1 b0 (lim f (by simp) L ⟨l,d,u⟩)
    rw [uniform_add,uniform_const,uniform_scale,uniform_scale] at hi
    simp only [List.map_cons,List.prod_cons]
    exact ⟨Rat.mul_nonneg lo t.1,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi t.1)
      (Rat.mul_le_mul_of_nonneg_left t.2 (Rat.le_trans lo hi))⟩

theorem chord_fibre_lower (S : List (FibreScore α)) {q : Rat} (q0 : 0<q) (q1 : q≤1)
    {b : Nat} (b0 : 0<b) (lim : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤b) (cap : Nat) :
    q^(b*cap)*jointMean (S.map Prod.fst)
      (fun L=>indicator (decide (fibreSum (S.map Prod.snd) L<b*cap)))≤
        (S.map (fun f=>1+(q^b-1)*chordRate b f)).prod := by
  apply Rat.le_trans _ (chord_product S q0 q1 b0 lim).2
  have proj := joint_fibre_product (S.map (fun f : FibreScore α => (f.1,(fun L => q^(f.2 L)))))
  simp only [List.map_map,Function.comp_def] at proj
  rw [←joint_scale,←proj]
  apply joint_mono
  intro L _
  have fp := fibre_power (S.map Prod.snd) L q0
  simp only [List.map_map,Function.comp_def] at fp
  rw [←fp]
  let a := fibreSum (S.map Prod.snd) L
  change q^(b*cap)*indicator (decide (a<b*cap))≤q^a
  by_cases h : a<b*cap
  · have d := Rat.mul_le_mul_of_nonneg_left (rat_pow_le_one (Rat.le_of_lt q0) q1 (b*cap-a))
      (Rat.pow_nonneg (Rat.le_of_lt q0) : 0≤q^a)
    rw [Rat.mul_one,←pow_add_inv _ q0,show a+(b*cap-a)=b*cap by omega] at d
    simpa [indicator,h] using d
  · simp only [indicator,h,decide_false, Bool.false_eq_true,ite_false,Rat.mul_zero]
    exact Rat.pow_nonneg (Rat.le_of_lt q0)

end BHPT.AtomPrep.PinSample
