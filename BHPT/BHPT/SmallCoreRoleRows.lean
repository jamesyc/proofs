module
public import BHPT.SmallCoreSafeScale

@[expose] public section

/-! Local weighted row bounds for the actual second-kind selectors,
using the same original copy membership at both role endpoints. -/
namespace BHPT.SmallCore.SafePairs.Shares
open Pairs
variable {l p : Nat} (S : Shares l p)

def lowInc : Fin p → Fin (p+p) := lowerInc
def highInc : Fin p → Fin (p+p) := upperInc

def smallerInc (e : Fin p) : Fin (p+p) :=
  if S.lowSmaller e then lowInc e else highInc e

def largerInc (e : Fin p) : Fin (p+p) :=
  if S.lowSmaller e then highInc e else lowInc e

def smallRoleWeight (e : Fin p) : Rat := S.incBase (S.smallerInc e)
def largeRoleWeight (e : Fin p) : Rat := S.incBase (S.largerInc e)

def leftRoleRow (x : Fin l) (j : Fin 1001) : List (Fin p) :=
  bucket (List.finRange p) S.scheme.graph.left (roleKey x j)
def rightRoleRow (x : Fin l) (j : Fin 1001) : List (Fin p) :=
  bucket (List.finRange p) S.scheme.graph.right (roleKey x j)

def bucketOrigin (j : Fin 1001) : Rat := (j.val:Rat)/1000

theorem bucketOrigin_unit (j : Fin 1001) : 0≤bucketOrigin j ∧ bucketOrigin j≤1 := by
  unfold bucketOrigin
  have a : (0:Rat)≤(j.val:Rat) := Rat.natCast_nonneg
  have b : (j.val:Rat)≤(1000:Rat) :=
    Rat.natCast_le_natCast.mpr (by have h := j.isLt; omega : j.val≤1000)
  grind

theorem shareBucket_range (x : Rat) (n : 0≤x) (u : x≤1) :
    bucketOrigin (shareBucket x n u)≤x ∧
    x≤bucketOrigin (shareBucket x n u)+(1:Rat)/1000 := by
  have a := shareBucket_lower x n u
  have b := shareBucket_upper x n u
  unfold bucketOrigin
  grind

theorem leftRole_range (x : Fin l) (j : Fin 1001) (e : Fin p) (mem : e∈S.leftRoleRow x j) :
    bucketOrigin j≤S.smallRoleWeight e ∧
    S.smallRoleWeight e≤bucketOrigin j+(1:Rat)/1000 := by
  have info := (S.scheme.graph_left_role e x j).mp ((mem_bucket ..).mp mem).2
  have bag := info.2.2
  cases h : S.lowSmaller e
  · simp only [scheme,h,Bool.false_eq_true,ite_false] at bag
    rw [←bag]
    simpa only [smallRoleWeight,smallerInc,h,Bool.false_eq_true,ite_false,highInc,upperInc,
      incBase,Fin.addCases_right,highBucket] using shareBucket_range (S.high e) (S.high_nonneg e) (S.high_atMostOne e)
  · simp only [scheme,h,ite_true] at bag
    rw [←bag]
    simpa only [smallRoleWeight,smallerInc,h,ite_true,lowInc,lowerInc,
      incBase,Fin.addCases_left,lowBucket] using shareBucket_range (S.low e) (S.nonneg e) (S.atMostOne e)

theorem rightRole_range (x : Fin l) (j : Fin 1001) (e : Fin p) (mem : e∈S.rightRoleRow x j) :
    bucketOrigin j≤S.largeRoleWeight e ∧
    S.largeRoleWeight e≤bucketOrigin j+(1:Rat)/1000 := by
  have info := (S.scheme.graph_right_role e x j).mp ((mem_bucket ..).mp mem).2
  have bag := info.2.2
  cases h : S.lowSmaller e
  · simp only [scheme,h,Bool.false_eq_true,ite_false] at bag
    rw [←bag]
    simpa only [largeRoleWeight,largerInc,h,Bool.false_eq_true,ite_false,lowInc,lowerInc,
      incBase,Fin.addCases_left,lowBucket] using shareBucket_range (S.low e) (S.nonneg e) (S.atMostOne e)
  · simp only [scheme,h,ite_true] at bag
    rw [←bag]
    simpa only [largeRoleWeight,largerInc,h,ite_true,highInc,upperInc,
      incBase,Fin.addCases_right,highBucket] using shareBucket_range (S.high e) (S.high_nonneg e) (S.high_atMostOne e)

namespace Choice
variable {S : Shares l p} (C : S.Choice)

def take (e : Fin p) : Bool := decide (e∈C.roles.K)

theorem take_true (e : Fin p) : C.take e=true ↔ e∈C.roles.K := Iff.of_eq decide_eq_true_eq

def selectedLeft (x : Fin l) (j : Fin 1001) : List (Fin p) := (S.leftRoleRow x j).filter C.take
def selectedRight (x : Fin l) (j : Fin 1001) : List (Fin p) := (S.rightRoleRow x j).filter C.take

private theorem filter_swap_length (L : List (Fin p)) (nd : L.Nodup)
    (key : Fin p→Fin (1001*l+1)) (r : Fin (1001*l+1)) :
    ((bucket (List.finRange p) key r).filter fun e => decide (e∈L)).length =
      (bucket L key r).length := by
  have same (e : Fin p) :
      e∈(bucket (List.finRange p) key r).filter (fun y => decide (y∈L)) ↔ e∈bucket L key r := by
    simp only [List.mem_filter,mem_bucket,List.mem_finRange,true_and,decide_eq_true_eq,and_comm]
  have dn : ((bucket (List.finRange p) key r).filter (fun y => decide (y∈L))).Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  exact ((List.perm_ext_iff_of_nodup dn (nd.filter _)).mpr same).length_eq

theorem selectedLeft_count (x : Fin l) (j : Fin 1001) :
    (C.selectedLeft x j).length=(bucket C.roles.K S.scheme.graph.left (roleKey x j)).length :=
  filter_swap_length C.roles.K C.roles.distinct _ _

theorem selectedRight_count (x : Fin l) (j : Fin 1001) :
    (C.selectedRight x j).length=(bucket C.roles.K S.scheme.graph.right (roleKey x j)).length :=
  filter_swap_length C.roles.K C.roles.distinct _ _

theorem leftQuota (x : Fin l) (j : Fin 1001) :
    let d := (S.leftRoleRow x j).length
    let c := (C.selectedLeft x j).length
    (14:Rat)/25*(d:Rat)-1≤(c:Rat) ∧ (c:Rat)≤(14:Rat)/25*(d:Rat)+1 ∧
    ((d-c:Nat):Rat)≤(14:Rat)/25*(d:Rat)+1 := by
  have a := C.roles.left x j
  rw [←C.selectedLeft_count x j] at a
  exact quota_counts a.1 a.2 (List.length_filter_le _ _)

theorem rightQuota (x : Fin l) (j : Fin 1001) :
    let d := (S.rightRoleRow x j).length
    let c := (C.selectedRight x j).length
    (14:Rat)/25*(d:Rat)-1≤(c:Rat) ∧ (c:Rat)≤(14:Rat)/25*(d:Rat)+1 ∧
    ((d-c:Nat):Rat)≤(14:Rat)/25*(d:Rat)+1 := by
  have a := C.roles.right x j
  rw [←C.selectedRight_count x j] at a
  exact quota_counts a.1 a.2 (List.length_filter_le _ _)

theorem right_second_weight (x : Fin l) (j : Fin 1001) :
    rowMass (C.selectedRight x j) S.largeRoleWeight ≤
      (14:Rat)/25*rowMass (S.rightRoleRow x j) S.largeRoleWeight+1+
      (1:Rat)/1000*((S.rightRoleRow x j).length:Rat) :=
  bucket_weight _ C.take _ (bucketOrigin j) (bucketOrigin_unit j) (S.rightRole_range x j)
    (C.rightQuota x j).2.1

theorem left_second_weight (x : Fin l) (j : Fin 1001) :
    rowMass ((S.leftRoleRow x j).filter fun e => !C.take e) S.smallRoleWeight ≤
      (14:Rat)/25*rowMass (S.leftRoleRow x j) S.smallRoleWeight+1+
      (1:Rat)/1000*((S.leftRoleRow x j).length:Rat) := by
  apply bucket_weight _ _ _ (bucketOrigin j) (bucketOrigin_unit j) (S.leftRole_range x j)
  have h := Graph.length_filter_split (S.leftRoleRow x j) C.take
  change (C.selectedLeft x j).length + _ = _ at h
  have eq : ((S.leftRoleRow x j).filter fun e => !C.take e).length =
      (S.leftRoleRow x j).length-(C.selectedLeft x j).length := by omega
  rw [eq]
  exact (C.leftQuota x j).2.2

end Choice
end BHPT.SmallCore.SafePairs.Shares
