module
public import BHPT.PhysicalJointWidth

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble FamilyAnchorState AtomDecomposition Binary Expansion TerminalMoments
variable {K c marked U H j v w D b a m r x Q : Nat} {α ρ C F : Rat}

structure CalibratedBase (K c marked U : Nat) (α ρ C F : Rat) : Prop where
  low : 48≤U
  atoms : 2*K+2≤U
  marks : 2*marked≤U
  depth : c≤U
  board : bulkCatalogueBound K α ρ≤U
  spoke : C^5*(α^3*C)≤U
  interior : 4*α^2*ρ⁻¹*ρ⁻¹≤U
  primary : 2*(2*F*(C+ρ⁻¹)^2)≤U
  pair : 2*α*ρ⁻¹≤U
  spine : 2*(24*Scaffold.gateCost C α ρ)≤U
  link : ρ⁻¹≤U
  paint : 2*C^2≤U
  base : 2*(24*C^4)≤U
  degree : 6*α/ρ≤U
  weight : α^3*ρ⁻¹≤U

def scaleIndex (K c marked H : Nat) (α ρ C F : Rat) :=
   H+(constants K c marked α ρ C F).sum+1

private theorem item_bound {L : List Nat} {x : Nat} (m : x∈L) : x≤L.sum := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with e|m
    · exact e.symm ▸ Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

theorem calibrated_base (wide : (constants K c marked α ρ C F).sum≤U) :
    CalibratedBase K c marked U α ρ C F := by
  have natural : ∀ x∈constants K c marked α ρ C F,x≤U :=
    fun _ h=>Nat.le_trans (item_bound h) wide
  refine ⟨natural _ ?_,natural _ ?_,natural _ ?_,natural _ ?_,natural _ ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_,actual_constant wide ?_⟩
  all_goals first | exact List.mem_cons_self | repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem public_width
    (meter : GuardScale v w K D b a m r (H*(v.log2.log2+1)^j))
    (quota : Q≤skeletonPerGuest v w K)
    (gate : x≤skeletonPerGuest v w K+m+3) :
    let u := scaleIndex K c marked H α ρ C F
    let R := 2^(u*(v.log2.log2+1)^j)
    CalibratedBase K c marked R α ρ C F ∧ D+1≤R ∧ Q≤R ∧ x≤R ∧
    2≤3*u ∧ H≤3*u ∧ R^3=2^((3*u)*(v.log2.log2+1)^j) := by
  intro u R
  have tall : 0<(v.log2.log2+1)^j := Nat.pow_pos (by omega)
  have u0 : 0<u := by unfold u scaleIndex;omega
  have ul : u≤u*(v.log2.log2+1)^j := Nat.le_mul_of_pos_right _ tall
  have dots : H+1≤u := by unfold u scaleIndex;omega
  have past := Nat.mul_le_mul_right ((v.log2.log2+1)^j) dots
  rw [Nat.add_mul,Nat.one_mul] at past
  have stretch : 2^(H*(v.log2.log2+1)^j+1)≤R :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add_one'] at stretch
  have h := meter.hub
  have e := meter.degree
  have m0 := meter.column
  refine ⟨calibrated_base ?_,by omega,by omega,by omega,by omega,by omega,?_⟩
  · apply Nat.le_trans _ (Nat.le_of_lt (Nat.lt_two_pow_self (n:=u*(v.log2.log2+1)^j)))
    apply Nat.le_trans _ ul
    unfold u scaleIndex
    omega
  · unfold R;rw [←Nat.pow_mul,Nat.mul_comm _ 3,Nat.mul_assoc]

end BHPT.AtomPrep.Decomp.Stage
