module
public import BHPT.SmallCoreSmallPairs

@[expose] public section

/-! Second-kind safe pairs are selected simultaneously on the
`(block,share bucket,side role)` degrees, never independently
at the two ends of a physical pair. -/
namespace BHPT.SmallCore.SafePairs

open BipartiteCopies
variable {l p : Nat}

def shareBucket (x : Rat) (nonneg : 0 ≤ x) (atMostOne : x ≤ 1) : Fin 1001 := by
  let z := ((1000:Rat)*x).floor
  have pos : 0≤z := Rat.le_floor_iff.mpr (by
    simpa only [Rat.intCast_zero] using
      (Rat.mul_nonneg (by decide : (0:Rat)≤1000) nonneg))
  have cap : z≤1000 := by
    have h := Rat.le_trans (Rat.floor_le ((1000:Rat)*x))
      (Rat.mul_le_mul_of_nonneg_left atMostOne (by decide : (0:Rat)≤1000))
    have hc : (z:Rat)≤((1000:Int):Rat) := by simpa using h
    exact Rat.intCast_le_intCast.mp hc
  have eq : (z.toNat:Int)=z := Int.toNat_of_nonneg pos
  exact ⟨z.toNat, by omega⟩

theorem shareBucket_lower (x : Rat) (nonneg : 0≤x) (atMostOne : x≤1) :
    ((shareBucket x nonneg atMostOne).val:Rat) ≤ 1000*x := by
  have a := Rat.mul_nonneg (by decide : (0:Rat)≤1000) nonneg
  have b : 0≤((1000:Rat)*x).floor :=
    (Rat.le_floor_iff).mpr (by simpa only [Rat.intCast_zero] using a)
  change ((((1000:Rat)*x).floor).toNat:Rat)≤1000*x
  have e := Int.toNat_of_nonneg b
  have h := Rat.floor_le ((1000:Rat)*x)
  rw [←e,Rat.intCast_natCast] at h
  exact h

theorem shareBucket_upper (x : Rat) (nonneg : 0≤x) (atMostOne : x≤1) :
    1000*x < ((shareBucket x nonneg atMostOne).val:Rat)+1 := by
  have a := Rat.mul_nonneg (by decide : (0:Rat)≤1000) nonneg
  have b : 0≤((1000:Rat)*x).floor :=
    (Rat.le_floor_iff).mpr (by simpa only [Rat.intCast_zero] using a)
  change 1000*x<((((1000:Rat)*x).floor).toNat:Rat)+1
  have e := Int.toNat_of_nonneg b
  have h := Rat.lt_floor_add_one ((1000:Rat)*x)
  rw [←e,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_one] at h
  exact h

def roleKey (x : Fin l) (j : Fin 1001) : Fin (1001*l+1) :=
  ⟨1001*x.val+j.val, by have a := x.isLt; have b := j.isLt; omega⟩

def dummy (l : Nat) : Fin (1001*l+1) := ⟨1001*l, by omega⟩

theorem roleKey_not_dummy (x : Fin l) (j : Fin 1001) : roleKey x j≠dummy l := by
  intro h
  have h' := congrArg Fin.val h
  change 1001*x.val+j.val=1001*l at h'
  have a := x.isLt
  have b := j.isLt
  omega

theorem roleKey_inj {x y : Fin l} {j k : Fin 1001} (h : roleKey x j=roleKey y k) :
    x=y ∧ j=k := by
  have h' := congrArg Fin.val h
  change 1001*x.val+j.val=1001*y.val+k.val at h'
  have a := j.isLt
  have b := k.isLt
  constructor <;> apply Fin.ext <;> omega

structure RoleScheme (l p : Nat) where
  active : Fin p→Bool
  leftBlock : Fin p→Fin l
  rightBlock : Fin p→Fin l
  leftBucket : Fin p→Fin 1001
  rightBucket : Fin p→Fin 1001

namespace RoleScheme
variable (V : RoleScheme l p)

def graph : BipartiteCopies (1001*l+1) (1001*l+1) p :=
  ⟨fun e => if V.active e then roleKey (V.leftBlock e) (V.leftBucket e) else dummy l,
   fun e => if V.active e then roleKey (V.rightBlock e) (V.rightBucket e) else dummy l⟩

def numerator (e : Fin p) : Nat := if V.active e then 14 else 0

theorem graph_left_role (e : Fin p) (x : Fin l) (j : Fin 1001) :
    V.graph.left e=roleKey x j ↔ V.active e=true ∧ V.leftBlock e=x ∧ V.leftBucket e=j := by
  cases h : V.active e
  · simp [graph,h,Ne.symm (roleKey_not_dummy x j)]
  · simp only [graph,h,ite_true,true_and]
    exact ⟨roleKey_inj, fun ⟨a,b⟩ => a ▸ b ▸ rfl⟩

theorem graph_right_role (e : Fin p) (x : Fin l) (j : Fin 1001) :
    V.graph.right e=roleKey x j ↔ V.active e=true ∧ V.rightBlock e=x ∧ V.rightBucket e=j := by
  cases h : V.active e
  · simp [graph,h,Ne.symm (roleKey_not_dummy x j)]
  · simp only [graph,h,ite_true,true_and]
    exact ⟨roleKey_inj, fun ⟨a,b⟩ => a ▸ b ▸ rfl⟩

def degreeLeft (x : Fin l) (j : Fin 1001) : Nat :=
  (bucket (List.finRange p) V.graph.left (roleKey x j)).length

def degreeRight (x : Fin l) (j : Fin 1001) : Nat :=
  (bucket (List.finRange p) V.graph.right (roleKey x j)).length

theorem mass_left (x : Fin l) (j : Fin 1001) :
    V.graph.weightedLeft V.numerator (roleKey x j)=14*V.degreeLeft x j := by
  change mass (bucket (List.finRange p) V.graph.left (roleKey x j)) V.numerator=_
  rw [show mass (bucket (List.finRange p) V.graph.left (roleKey x j)) V.numerator=
     mass (bucket (List.finRange p) V.graph.left (roleKey x j)) (fun _ => 14) by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro e mem
    have on := ((V.graph_left_role e x j).mp ((mem_bucket ..).mp mem).2).1
    simp [numerator,on]]
  exact mass_const _ _

theorem mass_right (x : Fin l) (j : Fin 1001) :
    V.graph.weightedRight V.numerator (roleKey x j)=14*V.degreeRight x j := by
  change mass (bucket (List.finRange p) V.graph.right (roleKey x j)) V.numerator=_
  rw [show mass (bucket (List.finRange p) V.graph.right (roleKey x j)) V.numerator=
     mass (bucket (List.finRange p) V.graph.right (roleKey x j)) (fun _ => 14) by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro e mem
    have on := ((V.graph_right_role e x j).mp ((mem_bucket ..).mp mem).2).1
    simp [numerator,on]]
  exact mass_const _ _

theorem mass_dummy : V.graph.weightedLeft V.numerator (dummy l)=0 := by
  change mass (bucket (List.finRange p) V.graph.left (dummy l)) V.numerator=0
  rw [show mass (bucket (List.finRange p) V.graph.left (dummy l)) V.numerator=
      mass (bucket (List.finRange p) V.graph.left (dummy l)) (fun _ => 0) by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro e mem
    have endEq := ((mem_bucket ..).mp mem).2
    cases h : V.active e
    · simp [numerator,h]
    · exact False.elim (roleKey_not_dummy _ _ (by simpa [graph,h] using endEq))]
  simp [mass_const]

structure Selection where
  K : List (Fin p)
  distinct : K.Nodup
  onlyActive : ∀ e∈K,V.active e=true
  left : ∀ x j,
    floorWeight (14*V.degreeLeft x j) 25≤(bucket K V.graph.left (roleKey x j)).length ∧
    (bucket K V.graph.left (roleKey x j)).length≤ceilWeight (14*V.degreeLeft x j) 25
  right : ∀ x j,
    floorWeight (14*V.degreeRight x j) 25≤(bucket K V.graph.right (roleKey x j)).length ∧
    (bucket K V.graph.right (roleKey x j)).length≤ceilWeight (14*V.degreeRight x j) 25

theorem choose : Nonempty V.Selection := by
  obtain ⟨K,nd,L,R⟩ := V.graph.round_weights V.numerator 25 (by decide) fun e => by
    unfold numerator
    split <;> decide
  refine ⟨⟨K,nd,?_,?_,?_⟩⟩
  · intro e mem
    have allowed := (L (dummy l)).2
    rw [V.mass_dummy] at allowed
    change (bucket K V.graph.left (dummy l)).length≤0 at allowed
    cases h : V.active e
    · have notEmpty : e∈bucket K V.graph.left (dummy l) :=
        (mem_bucket ..).mpr ⟨mem, by simp [graph,h]⟩
      have ne := List.length_pos_of_mem notEmpty
      omega
    · rfl
  · intro x j
    simpa only [V.mass_left] using L (roleKey x j)
  · intro x j
    simpa only [V.mass_right] using R (roleKey x j)

end RoleScheme
end BHPT.SmallCore.SafePairs
