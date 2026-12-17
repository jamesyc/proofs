module
public import BHPT.PinDyadicProtected
public import BHPT.PinProjectedPair
public import BHPT.NibblePotential

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble
variable {l r m v g : Nat}

noncomputable def groupReadSet (lines : Fin m→PinColor.Line l r) (n d : Nat) (A : List (Fin m)) :
    List (PlanAddress m) := A.flatMap (planReadSet lines n d)

theorem group_read_sub {lines : Fin m→PinColor.Line l r} {n d : Nat} {A : List (Fin m)} :
    groupReadSet lines n d A ⊆ planAddresses m n := by
  intro p hp
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
  exact (plan_read_mem.mp hx).1

noncomputable def groupOccupied {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (A : List (Fin m)) (ω : PlanAddress m→Bool) : Rat :=
  indicator (A.any (executePlan P (readPlan ω) d).mask)

noncomputable def groupStatus {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (A : List (Fin m)) (occupied : Bool) (ω : PlanAddress m→Bool) : Rat :=
  if occupied then groupOccupied P d A ω else 1-groupOccupied P d A ω

theorem indicator_eq_imp {a b : Bool} (h : indicator a=indicator b) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim ((show (0:Rat)≠1 by decide) h)
  · exact False.elim ((show (1:Rat)≠0 by decide) h)
  · rfl

theorem group_reads {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (A : List (Fin m)) :
    Reads (groupReadSet lines n d A) (groupOccupied P d A) := by
  intro ω σ eq
  have piece x (hx : x∈A) :
      (executePlan P (readPlan ω) d).mask x=(executePlan P (readPlan σ) d).mask x :=
    indicator_eq_imp
      (plan_selection_reads P d x ω σ (fun a h => eq a (List.mem_flatMap.mpr ⟨x,hx,h⟩)))
  unfold groupOccupied
  apply congrArg indicator
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x,h,p⟩ => ⟨x,h,piece x h ▸ p⟩,
    fun ⟨x,h,p⟩ => ⟨x,h,(piece x h).symm ▸ p⟩⟩

theorem group_status_reads {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (A : List (Fin m)) (active : Bool) :
    Reads (groupReadSet lines n d A) (groupStatus P d A active) := by
  intro ω σ e
  unfold groupStatus
  rw [group_reads P d A ω σ e]

theorem group_pair_projected {lines : Fin m→PinColor.Line l r} (Q : PinProjection lines v g)
    {n : Nat} {scope : Fin m→Bool} (P : DyadicPlan lines n scope) (d : Nat) (s : Rat)
    (A B : List (Fin m)) (a b : Bool)
    (far : ∀ x∈A,∀ y∈B,¬PairWithin Q.incidence (4*(n*(d+1))) (Q.token x).pair (Q.token y).pair) :
    expectation (planProb s) (planAddresses m n)
      (fun w => groupStatus P d A a w*groupStatus P d B b w)=
    expectation (planProb s) (planAddresses m n) (groupStatus P d A a)*
      expectation (planProb s) (planAddresses m n) (groupStatus P d B b) := by
  have sub : groupReadSet lines n d A ⊆ planAddresses m n := group_read_sub
  have disj : ∀ p∈groupReadSet lines n d B,p∉groupReadSet lines n d A := by
    intro p pb pa
    obtain ⟨x,hx,xR⟩ := List.mem_flatMap.mp pa
    obtain ⟨y,hy,yR⟩ := List.mem_flatMap.mp pb
    have u := Q.read_cone (plan_read_mem.mp xR).2
    have w := pair_reverse Q.symmetric (Q.read_cone (plan_read_mem.mp yR).2)
    have q := pair_join u w
    exact far x hx y hy ((by omega : 2*(n*(d+1))+2*(n*(d+1))=4*(n*(d+1))) ▸ q)
  exact disjoint_reads_product _ _ _ _ (plan_addresses_nodup _ _) sub disj _ _
    (group_status_reads P d A a) (group_status_reads P d B b)

theorem group_vacancy_mean {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (s : Rat) (A : List (Fin m)) :
    expectation (planProb s) (planAddresses m n) (groupStatus P d A false)=
       1-expectation (planProb s) (planAddresses m n) (groupOccupied P d A) := by
  unfold groupStatus
  change expectation (planProb s) (planAddresses m n) (fun w => 1-groupOccupied P d A w)=_
  rw [expectation_sub,exp_const]

end BHPT.AtomPrep.PinMerge
