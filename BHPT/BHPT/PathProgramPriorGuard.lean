module
public import BHPT.PathProgramSampler
public import BHPT.PathCaseAPriorGeometry
public import BHPT.PathCaseAAnchorSnapshot
public import BHPT.SolStaticAnchorLoss

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary NativeAnchorPaint
variable {g n c d h w K k l v : Nat} {F : Family g}

def pathSkeleton (w K v : Nat) := 4*(hubQuota w K v+3)
def pathOld (w K v m : Nat) := m*pathSkeleton w K v+1
def pathGuardCoeff (w K : Nat) := 8*(4*prepCoeff w K)^2

private theorem prior_raise {D m t E z : Nat} (R : GuardScale v w K D t E m k z) :
    D+1≤2^(4*z) ∧ k≤4*z ∧ E*D≤2^(4*z) ∧ E≤2^(4*z) ∧
    pathOld w K v m≤2^(4*z) ∧ pathSkeleton w K v≤2^(4*z) := by
  let N := 2^z
  have two : 2≤N := by simpa [N] using Nat.pow_le_pow_right (n:=2) (by decide) R.pos
  have ep : E≤N := R.rare
  have mp : m≤N := R.column
  have dp : D+1≤N := R.degree
  have hp : pathSkeleton w K v≤N+1 := by
    have a := R.hub;unfold pathSkeleton;unfold skeletonPerGuest at a;omega
  have d : D≤N := by omega
  have p := Nat.mul_le_mul ep d
  have q := Nat.mul_le_mul mp hp
  rw [Nat.mul_add,Nat.mul_one] at q
  have n2 := Nat.mul_le_mul_left N two
  have n3 := Nat.mul_le_mul_left (N*N) two
  have n4 := Nat.mul_le_mul_left (N*N*N) two
  rw [Nat.mul_comm 4 z,Nat.pow_mul,show ((2^z)^4)=(N*N*N*N) by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two]]
  have r := R.rad
  unfold pathOld
  omega

namespace PathOpening
variable {P : (i : Fin g)→BarePacking (F i)} {U : Orders c d h}
    {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Old" => pathOld w K (hostOrder n) A.X.columnCap
local notation "Sk" => pathSkeleton w K (hostOrder n)
local notation "Giant" => 2^(pathGuardCoeff w K*(Nat.log2 (Nat.log2 (hostOrder n))+1)^20)

theorem path_skeleton (i) : (A.S.D i).skeleton.length≤Sk :=
  Nat.le_trans (A.S.plans i).skeleton_bound (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (A.S.priced i).hubCount _))

theorem path_initial_degree :
    (∀ y,(oldNeighbors A.X.skeletonEdges y).length≤Old) ∧
    (∀ y,(PinColumnGuard.skeletonRows A.X.occupied y).length≤Old) :=
  A.X.pin_guard_geometry Sk Old A.path_skeleton (by
    have r : 1≤Sk := by unfold pathSkeleton;omega
    rw [Nat.max_eq_right r];exact Nat.le_succ _)

theorem path_static (P₀ : NativeAnchorPaint N g 5) (openEdge : ∀ e,P₀.staticEdge e=true) (x) :
    anchorReject ((P₀.blockSkeleton A.X.occupied A.X.skeletonEdges).queryEdge x)≤Old :=
  Nat.le_trans (P₀.static_edge_loss A.X.occupied A.X.skeletonEdges openEdge x)
    (Nat.succ_le_succ (A.X.physical_skeleton_degree Sk A.path_skeleton x))

variable {paint : BulkPaint (hostOrder n) g 5}
    {O : BulkHubOffer paint A.X.hub} (M : BulkSelection O)
    (old : M.old=A.X.skeletonEdges) (occupied : M.sk=A.X.occupied)
    (rare : M.Z=A.J.pin.exceptional) (rad : M.radius=A.X.bound.radius)

include old occupied rare rad in
theorem prior_guard :
    (∀ h∈A.X.hub,(oldNeighbors M.old h.site).length≤Old) ∧ (∀ i,(M.sk i).length≤Sk) ∧
    (∀ y,D₀*(1+(oldNeighbors M.old y).length+(PinColumnGuard.skeletonRows M.sk y).length+
      (D₀+1)^M.radius+M.Z.length*D₀)≤Giant) ∧
    M.guardCap D₀ Old Sk+Old≤Giant := by
  have d := A.path_initial_degree
  refine ⟨(by rw [old];exact fun h _=>d.1 h.site),?_,?_⟩
  · rw [occupied];intro i
    rw [Scaffold.occupied,List.length_map]
    exact A.path_skeleton i
  have p : 0<4*prepCoeff w K := by unfold prepCoeff scaffoldMultiplier terminalScaffoldCoefficient;omega
  apply path_prior_guard_subpower M (4*prepCoeff w K) 10 D₀ Old Sk p
  rw [old,occupied,rare,rad]
  obtain ⟨a,b,t,e,f,r⟩ := prior_raise A.frame.guard
  have i := A.J.pin.exceptional_bound
  have z : 4*prepLevel w K N=(4*prepCoeff w K)*(Nat.log2 (Nat.log2 N)+1)^10 := (Nat.mul_assoc _ _ _).symm
  rw [z] at a b t e f r
  exact ⟨a,b,Nat.le_trans (Nat.mul_le_mul_right _ i) t,Nat.le_trans i e,f,r,
    fun y=>Nat.le_trans (d.1 y) f,fun y=>Nat.le_trans (d.2 y) f⟩
end PathOpening
end BHPT.AtomPrep.Parity
