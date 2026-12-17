module
public import BHPT.SmallCoreSampleSelect

@[expose] public section

/-! Read plans refer to the actual original ordered sample sites.
Each site has a fixed guest, pool, and bounded normalized demand.
The legal entered palette remains history-dependent. -/
namespace BHPT.SmallCore.SampleFactorial
open SafePairs MaskGram

structure Site (b p : Nat) where
  guest : Fin b
  pool : Fin p
  weight : Rat
  weight0 : 0≤weight
  weight1 : weight≤1

structure PoolLayout (b p : Nat) where
  poolOf : Fin b→Fin p
  minDenom : Fin p→Nat
  pos : ∀ j,0<minDenom j
  mask : Fin b→Fin b→Bool

def PoolLayout.allows (P : PoolLayout b p) (i : Fin b) (j : Fin p) (x : Fin b) : Bool :=
  decide (P.poolOf x=j) && P.mask i x

def PoolLayout.inPool (P : PoolLayout b p) (j : Fin p) (Y : List (Fin b)) : List (Fin b) :=
  Y.filter fun x => decide (P.poolOf x=j)

def PoolLayout.poolSize (P : PoolLayout b p) (j : Fin p) : Nat :=
  (P.inPool j (List.finRange b)).length

def rateFor (P : PoolLayout b p) (Y : List (Fin b)) (i : Fin b) (j : Fin p) : Rat :=
  ((Y.filter (P.allows i j)).length:Rat)/(P.minDenom j:Rat)

theorem rateFor_nonneg (P : PoolLayout b p) (Y : List (Fin b)) (i : Fin b) (j : Fin p) :
    0≤rateFor P Y i j := by
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (P.pos j))))

def selectedWeight (I : List (Fin b)) (s : Site b p) : Rat :=
  if s.guest∈I then s.weight else 0

theorem selectedWeight_range (I : List (Fin b)) (s : Site b p) :
    0≤selectedWeight I s ∧ selectedWeight I s≤1 := by
  unfold selectedWeight
  split
  · exact ⟨s.weight0,s.weight1⟩
  · decide

def readsFor (P : PoolLayout b p) (I Y : List (Fin b)) (L : List (Site b p)) :
    List (SampleRead b) :=
  L.map fun s => ⟨Y,selectedWeight I s,rateFor P Y s.guest s.pool,
    (selectedWeight_range I s).1,(selectedWeight_range I s).2,rateFor_nonneg P Y _ _⟩

/-- This invariant is proved by the actual sample-placement rules, not
by guessing a target-dependent starting graph. -/
def actualLayout (P : PoolLayout b p) : {n : Nat}→ForestRun b n→List (Site b p)→Prop
  | _,.finished,[] => True
  | _,.draw A _ _ next,s::L =>
      P.minDenom s.pool≤A.length ∧
      (∀ x∈A,P.allows s.guest s.pool x=true) ∧
      ∀ a,actualLayout P (next a) L
  | _,_,_ => False

theorem real_layout_read_bound (P : PoolLayout b p) (R : ForestRun b n) (L : List (Site b p))
    (live : actualLayout P R L) (I Y : List (Fin b)) : boundedReads R (readsFor P I Y L) := by
  induction R generalizing L with
  | finished =>
    cases L with
    | nil => trivial
    | cons _ _ => exact False.elim live
  | @draw n A pos nd next ih =>
    cases L with
    | nil => exact False.elim live
    | cons s L =>
      change P.minDenom s.pool≤A.length ∧
        (∀ x∈A,P.allows s.guest s.pool x=true) ∧ ∀ a,actualLayout P (next a) L at live
      exact ⟨masked_hit_envelope A Y (P.allows s.guest s.pool) nd live.2.1
        (P.minDenom s.pool) (P.pos s.pool) live.1,fun a => ih a L (live.2.2 a)⟩

def originalHits (L : List (Site b p)) (tr : List (Fin b)) (I Y : List (Fin b)) : List Rat :=
  (List.zip L tr).map fun e => if e.1.guest∈I ∧ e.2∈Y then e.1.weight else 0

theorem readsFor_same_hits (P : PoolLayout b p) (I Y : List (Fin b))
    (L : List (Site b p)) (tr : List (Fin b)) :
    realized (readsFor P I Y L) tr=originalHits L tr I Y := by
  induction L generalizing tr with
  | nil => rfl
  | cons s L ih =>
    cases tr with
    | nil => rfl
    | cons x tr =>
      simp only [readsFor,List.map_cons,realized,SampleRead.hit,selectedWeight,
        originalHits,List.zip_cons_cons]
      rw [←show readsFor P I Y L=L.map _ by rfl,ih]
      by_cases h : s.guest∈I <;> by_cases t : x∈Y <;> simp [h,t,originalHits]

def siteMass (L : List (Site b p)) (i : Fin b) (j : Fin p) : Rat :=
  rowMass L (fun s => if s.guest=i ∧ s.pool=j then s.weight else 0)

theorem siteMass_nonneg (L : List (Site b p)) (i : Fin b) (j : Fin p) :
    0≤siteMass L i j := by
  unfold siteMass
  have g := rowMass_le L (fun _ => 0) (fun s => if s.guest=i ∧ s.pool=j then s.weight else 0) (by
    intro s _
    split
    · exact s.weight0
    · exact Rat.le_refl)
  rwa [rowMass_const,Rat.zero_mul] at g

theorem forecast_factor (P : PoolLayout b p) (I Y : List (Fin b)) (L : List (Site b p))
    (ind : I.Nodup) :
    (forecast (readsFor P I Y L)).sum =
      rowMass (List.finRange p) (fun j => rowMass I (fun i => siteMass L i j*rateFor P Y i j)) := by
  unfold forecast readsFor
  rw [List.map_map]
  change rowMass L (fun s => selectedWeight I s*rateFor P Y s.guest s.pool)=_
  have f (i : Fin b) (j : Fin p) :
      siteMass L i j*rateFor P Y i j=
        rowMass L (fun s => if s.guest=i ∧ s.pool=j then s.weight*rateFor P Y i j else 0) := by
    have h := rowMass_scale L (fun s => if s.guest=i ∧ s.pool=j then s.weight else 0) (rateFor P Y i j)
    rw [Rat.mul_comm (siteMass L i j)]
    unfold siteMass
    rw [←h]
    apply rowMass_congr
    intro s _
    split <;> simp [Rat.mul_comm]
  have k (j : Fin p) :
      rowMass I (fun i => siteMass L i j*rateFor P Y i j)=
        rowMass L (fun s => rowMass I (fun i =>
          if s.guest=i ∧ s.pool=j then s.weight*rateFor P Y i j else 0)) := by
    rw [rowMass_congr I _ _ (fun i _ => f i j),rowMass_swap]
  rw [rowMass_congr (List.finRange p) _ _ (fun j _ => k j),rowMass_swap]
  apply rowMass_congr
  intro s _
  have point (j : Fin p) : rowMass I (fun i =>
      if s.guest=i ∧ s.pool=j then s.weight*rateFor P Y i j else 0)=
      if s.pool=j then selectedWeight I s*rateFor P Y s.guest j else 0 := by
    by_cases e : s.pool=j
    · simp only [e,and_true,ite_true]
      have v : (fun i => if s.guest=i then s.weight*rateFor P Y i j else 0)=
          (fun i => if s.guest=i then s.weight*rateFor P Y s.guest j else 0) := by
        funext i
        by_cases hi : s.guest=i <;> simp [hi]
      rw [v,rowMass_point I ind]
      unfold selectedWeight
      split <;> simp [Rat.zero_mul]
    · simp only [e,and_false,ite_false,rowMass_const,Rat.zero_mul]
  rw [rowMass_congr (List.finRange p) _ _ (fun j _ => point j)]
  have eq : (fun j => if s.pool=j then selectedWeight I s*rateFor P Y s.guest j else 0)=
      (fun j => if s.pool=j then selectedWeight I s*rateFor P Y s.guest s.pool else 0) := by
    funext j
    by_cases h : s.pool=j <;> simp [h]
  rw [eq,rowMass_point _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

end BHPT.SmallCore.SampleFactorial
