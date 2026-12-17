module
public import BHPT.SmallCoreSpreadContacts
public import BHPT.SmallCoreActualDeepRoster
public import BHPT.SmallCoreActualSpreadBudget

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual)
  (A : Z.NativeAuxTape) (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)
  {k : Nat}
local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n Paper.R)
local notation "d₀" => (List.length (spreadLabels Z A))

variable {C : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))}

/-- Select the actual auxiliary tape and the unique accumulated bills
at the first spread decision. All bounds are on those same receipts. -/
theorem start_spread_native (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (largest : S.Largest) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (bill : E.Perm S₀)
    (clear : ∀ e∈Z.internalDebits++E,¬onPanel (C++Z.exceptionPassive) e)
    (sc : Scale n Paper.R Paper.δ) (ok : Accepted G n Paper.R (kept F m D))
    (beta : Paper.farRate≤β)
    (passive : (p:Rat)≤BlockClass.theta Paper.R*(n:Rat)) (shape : p<8*C.length)
    (nk : n≤k) (pay : k≤4*n)
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k) :
    ∃ A : Z.NativeAuxTape, A.U=C ∧ A.peelPaid=S₀ ∧ HEq A.peel S ∧ A.peel.Largest ∧
      A.peelPaid⊆A.pre.payment ∧ (10^55)^100≤A.U.length ∧
      ∃ B : Z.AuxPrefixBook A.M A.pre A.peelPaid,Z.SpreadStart A B k := by
  have enough := Paper.actual_width Z
  have width0 := sc.wpos
  have big : 100*10^100≤n := by omega
  have half : 2*(p+Z.roster.debris.length)≤k := by
    have l := Z.actual_roster_length S
    omega
  have capacity : Z.exceptionActive.length*k≤tipStop n*(Z.restLabels.length/100) := by
    have v := Paper.actual_spread_tip_budget Z beta sc big
      (old:=Z.exceptionActive.length*k) (any:=0) (by
        rw [Nat.mul_comm,exceptionActive,List.length_map]
        exact Nat.mul_le_mul_right _ pay) (Nat.zero_le _)
    exact Nat.le_trans (Nat.le_add_right _ _) v
  have rate : 40*BlockClass.theta Paper.R≤β := Rat.le_trans (by decide +kernel) beta
  have positive : 0<tipStop n := Nat.div_pos big (by decide)
  obtain ⟨Y,eq,eq',exactPeel,maximal,real,init,contained,T,cap,massCap,contact,debt,fc⟩ :=
    Z.native_large_with_actual_rates S largest run bill clear sc ok rate passive shape
      positive half capacity sizes
  refine ⟨Y,eq,eq',exactPeel,maximal,contained,?_,T,
    sc,ok,beta,passive,by rw [eq];exact shape,half,pay,sizes,real,init,cap,massCap,contact,debt,fc⟩
  rw [eq]
  exact Z.actual_deep_roster S sc ok (by intro h;rw [h,List.length_nil] at shape;omega) shape

end BHPT.SmallCore.Regular.Layout
