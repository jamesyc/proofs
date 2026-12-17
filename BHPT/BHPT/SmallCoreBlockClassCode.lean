module
public import BHPT.SmallCoreHeavyRawRanks
public import BHPT.SmallCoreDiffuseClass

@[expose] public section

/-! Explicit finite class keys in VL §1. The canonical heavy rank
words use exact rational floor bins, and their length is bounded
independently of the original host order. -/
namespace BHPT.SmallCore.BlockClass
open SafePairs DiffuseOwner Heavy

def precision (R : Nat) : Rat := (R:Rat)⁻¹

def theta (R : Nat) : Rat := precision R*precision R

theorem precision_pos {R : Nat} (pos : 0<R) : 0<precision R :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)

theorem theta_inverse (R : Nat) : theta R=((R^2:Nat):Rat)⁻¹ := by
  rw [theta,precision,Nat.pow_succ,Nat.pow_one,Rat.natCast_mul,Rat.inv_mul_rev]

theorem theta_pos {R : Nat} (pos : 0<R) : 0<theta R :=
  Rat.mul_pos (precision_pos pos) (precision_pos pos)

theorem rank_width (R : Nat) (n : Nat) : theta R*theta R*(n:Rat)=((R^4:Nat):Rat)⁻¹*(n:Rat) := by
  rw [theta_inverse,show R^4=R^2*R^2 by rw [←Nat.pow_add],Rat.natCast_mul,Rat.inv_mul_rev]

def wordCount (D : Nat) : Nat→Nat
  | 0 => 1
  | m+1 => 1+D*wordCount D m

def words (alphabet : List α) : Nat→List (List α)
  | 0 => [[]]
  | m+1 => []::alphabet.flatMap (fun u => (words alphabet m).map (u::·))

theorem words_length (K : List α) (m : Nat) : (words K m).length=wordCount K.length m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [words,wordCount,List.length_cons,List.length_flatMap,List.length_map,ih]
    rw [DegreeLedger.sum_map_const,Nat.mul_comm]
    omega

theorem mem_words (K : List α) (m : Nat) (xs : List α)
    (fits : xs.length≤m) (letters : ∀ x∈xs,x∈K) : xs∈words K m := by
  induction m generalizing xs with
  | zero =>
    have eq : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [eq,words]
  | succ m ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      simp only [List.length_cons] at fits
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,letters x List.mem_cons_self,List.mem_map.mpr
          ⟨xs,ih xs (by omega) (fun y ym => letters y (List.mem_cons_of_mem _ ym)),rfl⟩⟩)

inductive Flavor
  | diffuse
  | concentrated (bins : List Int)
  deriving DecidableEq

structure Code where
  sizeBin : Int
  flavor : Flavor
  deriving DecidableEq

def rangeInts (D : Nat) : List Int := (List.range D).map Int.ofNat

theorem range_ints_length (D : Nat) : (rangeInts D).length=D := by simp [rangeInts]

theorem range_ints_mem (D : Nat) (v : Int) (low : 0≤v) (high : v<(D:Int)) :
    v∈rangeInts D := by
  refine List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr ?_,Int.toNat_of_nonneg low⟩
  omega

def maxRank (R : Nat) : Nat := 2*R^2

def rankAlphabet (R : Nat) : Nat := 2*R^4+1

def sizeAlphabet (R : Nat) : Nat := 2*R+1

def flavorKeys (R : Nat) : List Flavor :=
  .diffuse::(words (rangeInts (rankAlphabet R)) (maxRank R)).map Flavor.concentrated

def keys (R : Nat) : List Code :=
  (rangeInts (sizeAlphabet R)).flatMap (fun s => (flavorKeys R).map (Code.mk s))

def classBound (R : Nat) : Nat := sizeAlphabet R*(1+wordCount (rankAlphabet R) (maxRank R))

theorem keys_length (R : Nat) : (keys R).length=classBound R := by
  unfold keys classBound
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [DegreeLedger.sum_map_const,range_ints_length,Nat.mul_comm]
  unfold flavorKeys
  rw [List.length_cons,List.length_map,words_length,range_ints_length,Nat.add_comm]

def concentratedFlag (T : Tree) (R n : Nat) : Bool :=
  T.coreLabels.any (fun u => decide (precision R*(n:Rat)<(tipCount T u:Rat)))

def rankBins (T : Tree) (R n : Nat) : List Int :=
  (heavyList T (theta R) n).map
    (fun u => Raw.pileClass (tipCount T u) (theta R*theta R*(n:Rat)))

def code (F : Family m) (R n : Nat) (i : Fin m) : Code where
  sizeBin := sizeClass F (precision R) n i
  flavor := if concentratedFlag (F i) R n then .concentrated (rankBins (F i) R n) else .diffuse

theorem concentrated_flag (T : Tree) (R n : Nat) :
    concentratedFlag T R n=true ↔
      ∃ u∈T.coreLabels,precision R*(n:Rat)<(tipCount T u:Rat) := by
  simp [concentratedFlag]

theorem diffuse_flag (T : Tree) (R n : Nat) :
    concentratedFlag T R n=false ↔
      ∀ u∈T.coreLabels,(tipCount T u:Rat)≤precision R*(n:Rat) := by
  rw [←Bool.not_eq_true,concentrated_flag]
  simp [Rat.not_lt]

private theorem floor_key (a n D : Nat) (n0 : 0<n) (D0 : 0<D) (cap : a≤2*n) :
    (((a:Rat)/((D:Rat)⁻¹*(n:Rat))).floor)∈rangeInts (2*D+1) := by
  let w := (D:Rat)⁻¹*(n:Rat)
  have d0 := Rat.natCast_pos.mpr D0
  have w0 : 0<w := Rat.mul_pos (Rat.inv_pos.mpr d0) (Rat.natCast_pos.mpr n0)
  let x := (a:Rat)/w
  have x0 : 0≤x := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr w0))
  have capR := Rat.natCast_le_natCast.mpr cap
  push_cast at capR
  have hi : x≤2*(D:Rat) := by
    apply div_le_from_mul w0
    calc
      _≤2*(n:Rat) := capR
      _=_ := by rw [show w=(D:Rat)⁻¹*(n:Rat) from rfl,←Rat.mul_assoc,
        Rat.mul_assoc (2:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt d0),Rat.mul_one]
  have casts : ((2*D:Int):Rat)=2*(D:Rat) := by push_cast; rfl
  -- The previous bound is an upper bound on the floor itself.
  apply range_ints_mem
  · exact Rat.le_floor_iff.mpr (by simpa using x0)
  · have z : (x.floor:Rat)≤((2*D:Int):Rat) := Rat.le_trans (Rat.floor_le x) (casts.symm ▸ hi)
    have c := Rat.intCast_le_intCast.mp z
    change x.floor<((2*D+1:Nat):Int)
    omega

theorem code_mem_keys (F : Family m) (R n : Nat) (R0 : 0<R) (n0 : 0<n)
    (i : Fin m) (enough : 2≤(F i).size) (cap : (F i).size≤2*n) :
    code F R n i∈keys R := by
  have sizeHit : sizeClass F (precision R) n i∈rangeInts (sizeAlphabet R) :=
    floor_key (F i).size n R n0 R0 cap
  have weightCap (u : Fin (F i).order) : tipCount (F i) u≤2*n := by
    apply Nat.le_trans _ cap
    unfold tipCount withheldLeaves leafSpokes spokes Tree.size
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  have wordsHit : rankBins (F i) R n∈words (rangeInts (rankAlphabet R)) (maxRank R) := by
    apply mem_words
    · rw [rankBins,List.length_map]
      have q := heavy_count_le (F i) (theta R) n n0 (theta_pos R0) enough cap
      have z : (2:Rat)/theta R=(maxRank R:Rat) := by
        rw [theta_inverse,Rat.div_def,Rat.inv_inv,maxRank,Rat.natCast_mul]
        rfl
      rw [z] at q
      exact Rat.natCast_le_natCast.mp q
    · intro v vm
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp vm
      unfold Raw.pileClass rankAlphabet
      rw [rank_width]
      exact floor_key (tipCount (F i) u) n (R^4) n0 (Nat.pow_pos R0) (weightCap u)
  unfold keys code
  refine List.mem_flatMap.mpr ⟨_,sizeHit,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  split
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,wordsHit,rfl⟩)
  · exact List.mem_cons_self

end BHPT.SmallCore.BlockClass
