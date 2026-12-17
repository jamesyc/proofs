module
public import BHPT.SmallCoreFlowCuts

@[expose] public section

/-! Quantize complementary flow corrections on the actual block graph.
A signed row imbalance bounded by the smaller cut capacity is paid by
a simultaneous integral assignment of twice the edge capacity. -/
namespace BHPT.SmallCore.ComplementaryFlow
open SafePairs.Native
variable {v : Nat}

def signedMass (A : List α) (d : α→Int) : Int := (A.map d).sum

private theorem cast_mass (A : List α) (d : α→Nat) :
    (mass A d:Int)=signedMass A (fun x => (d x:Int)) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [mass,signedMass,Int.natCast_add] at *; omega

private theorem signed_add (A : List α) (a d : α→Int) :
    signedMass A (fun x => a x+d x)=signedMass A a+signedMass A d := by
  induction A with
  | nil => rfl
  | cons a' A ih =>
    change (a a'+d a')+signedMass A (fun x => a x+d x)=
      (a a'+signedMass A a)+(d a'+signedMass A d)
    rw [ih]
    omega

theorem signed_complement (A : List (Fin v)) (nd : A.Nodup) (d : Fin v→Int) :
    signedMass A d+signedMass (complement A) d=signedMass (List.finRange v) d := by
  have perm := Hall.perm_without (List.nodup_finRange v) nd (fun x _ => List.mem_finRange x)
  have eq {P Q : List Int} (p : P.Perm Q) : P.sum=Q.sum := by
    induction p with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap a b Z => simp [Int.add_left_comm]
    | trans a b ih₁ ih₂ => exact ih₁.trans ih₂
  have h := eq (perm.map d)
  simpa [complement,signedMass] using h

private theorem signed_bounded (A : List α) (d : α→Int) (u : Nat)
    (bound : ∀ x∈A,-(u:Int)≤d x ∧ d x≤(u:Int)) :
    -((A.length*u:Nat):Int)≤signedMass A d ∧ signedMass A d≤(A.length*u:Nat) := by
  induction A with
  | nil => simp [signedMass]
  | cons x A ih =>
    have both := bound x List.mem_cons_self
    have two := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    change -(((A.length+1)*u:Nat):Int)≤d x+signedMass A d ∧
      d x+signedMass A d≤(((A.length+1)*u:Nat):Int)
    rw [Nat.add_mul,Nat.one_mul,Int.natCast_add]
    omega

def correctedQuota (H : Graph v) (u : Nat) (d : Fin v→Int) (i : Fin v) : Nat :=
  ((u*(H.degree i):Nat)+d i).toNat

theorem quota_cast {H : Graph v} {u : Nat} {d : Fin v→Int} {i : Fin v}
    (possible : 0≤((u*H.degree i:Nat):Int)+d i) :
    (correctedQuota H u d i:Int)=((u*H.degree i:Nat):Int)+d i :=
  Int.toNat_of_nonneg possible

theorem quota_mass {H : Graph v} {u : Nat} {d : Fin v→Int}
    (fit : ∀ i,0≤((u*H.degree i:Nat):Int)+d i) (A : List (Fin v)) :
    (mass A (correctedQuota H u d):Int)=((u*mass A H.degree:Nat):Int)+signedMass A d := by
  rw [cast_mass,←mass_scale,cast_mass,←signed_add]
  unfold signedMass
  exact congrArg List.sum (List.map_congr_left (fun i _ => quota_cast (fit i)))

theorem correction_possible (H : Graph v) (u rate : Nat) (d : Fin v→Int)
    (v4 : 4≤v) (near : ∀ x,v≤H.degree x+3)
    (small : rate≤u*(v/2-2))
    (bound : ∀ i,-(rate:Int)≤d i ∧ d i≤(rate:Int)) :
    ∀ i,0≤((u*H.degree i:Nat):Int)+d i := by
  intro i
  have le := near i
  have t : v/2-2≤H.degree i := by omega
  have put := Int.ofNat_le.mpr (Nat.le_trans small (Nat.mul_le_mul_left u t))
  have hh := (bound i).1
  omega

theorem correction_cuts (H : Graph v) (u rate : Nat) (d : Fin v→Int)
    (v4 : 4≤v) (near : ∀ x,v≤H.degree x+3)
    (small : rate≤u*(v/2-2))
    (bound : ∀ i,-(rate:Int)≤d i ∧ d i≤(rate:Int))
    (total : signedMass (List.finRange v) d=0) (X : List (Fin v)) (nd : X.Nodup) :
    (2*u)*(H.induce X).edges.length≤mass X (correctedQuota H u d) := by
  have sh := cross_min H v4 near X nd
  let t := min X.length (complement X).length
  have crossRoom : t*rate≤u*(cross H X).length := by
    calc
      _ ≤ t*(u*(v/2-2)) := Nat.mul_le_mul_left _ small
      _ = u*(t*(v/2-2)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ sh
  have signed : -((t*rate:Nat):Int)≤signedMass X d := by
    by_cases lo : X.length≤(complement X).length
    · change -((min X.length (complement X).length*rate:Nat):Int)≤_
      rw [Nat.min_eq_left lo]
      exact (signed_bounded X d rate (fun i _ => bound i)).1
    · change -((min X.length (complement X).length*rate:Nat):Int)≤_
      rw [Nat.min_eq_right (Nat.le_of_not_ge lo)]
      have s := signed_complement X nd d
      rw [total] at s
      have h := (signed_bounded (complement X) d rate (fun i _ => bound i)).2
      omega
  have target := quota_mass (correction_possible H u rate d v4 near small bound) X
  rw [degree_cut H X nd,Nat.mul_add,Int.natCast_add,←Nat.mul_assoc,Nat.mul_comm u 2] at target
  have c := Int.ofNat_le.mpr crossRoom
  exact Int.ofNat_le.mp (by omega : (((2*u)*(H.induce X).edges.length:Nat):Int)≤
    (mass X (correctedQuota H u d):Int))

/-- Integer complementary corrections exist on the actual almost
complete graph. The native graph supplies the degree hypothesis. -/
theorem integral_correction (H : Graph v) (u rate : Nat) (d : Fin v→Int)
    (v4 : 4≤v) (near : ∀ x,v≤H.degree x+3)
    (small : rate≤u*(v/2-2))
    (bound : ∀ i,-(rate:Int)≤d i ∧ d i≤(rate:Int))
    (total : signedMass (List.finRange v) d=0) :
    Nonempty (Assignment H (2*u) (correctedQuota H u d)) := by
  apply solve
  · have targets := quota_mass (correction_possible H u rate d v4 near small bound) (List.finRange v)
    rw [degree_total H,total,Int.add_zero,←Nat.mul_assoc,Nat.mul_comm u 2] at targets
    exact Int.ofNat_inj.mp targets
  · exact correction_cuts H u rate d v4 near small bound total

theorem without_cycle_correction (v : Nat) (u rate : Nat) (d : Fin v→Int)
    (v4 : 4≤v) (small : rate≤u*(v/2-2))
    (bound : ∀ i,-(rate:Int)≤d i ∧ d i≤(rate:Int))
    (total : signedMass (List.finRange v) d=0) :
    Nonempty (Assignment (withoutCycle v) (2*u) (correctedQuota (withoutCycle v) u d)) :=
  integral_correction (withoutCycle v) u rate d v4 without_cycle_degree small bound total

end BHPT.SmallCore.ComplementaryFlow
