module
public import BHPT.SmallCoreSettledBlock

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {F : Family m} {n R : Nat} {δ : Rat}

/-- No order is chosen after the input family. -/
def width (n R : Nat) := evenBlock (BlockClass.blockQ R) n
def coreBudget (n R : Nat) := n/coreDen (BlockClass.blockQ R) R
def orderBound (R : Nat) := withinBlockCutoff (BlockClass.blockQ R) R

structure Scale (n R : Nat) (δ : Rat) : Prop where
  big : 1000000≤R
  slack : 600000*precision R≤δ
  budget : 125*δ≤sampleAlpha
  large : orderBound R≤n

namespace Scale
variable (p : Scale n R δ)
include p

theorem Rpos : 0<R := by have h:=p.big;omega
theorem many : R≤BlockClass.blockQ R := by
  have low := Nat.pow_le_pow_right p.Rpos (by decide : 1≤2)
  rw [Nat.pow_one] at low
  exact Nat.le_trans low (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))

theorem enough : 2*BlockClass.blockQ R≤n := by
  have lower : Heavy.heavyBlockCutoff (BlockClass.blockQ R) (BlockClass.maxRank R)≤n :=
    Nat.le_trans (Nat.le_max_right _ _) p.large
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2))) lower

theorem npos : 0<n := Nat.lt_of_lt_of_le
  (Nat.mul_pos (by decide) (BlockClass.blockQ_pos p.Rpos)) p.enough

theorem packed : BlockParameters (width n R) n (BlockClass.blockQ R) (coreBudget n R) R δ :=
  block_parameters p.big p.many
    (by have a:=precision_pos p.big;have z:=p.slack;grind) p.budget
    (Nat.le_trans (Nat.le_max_left _ _) p.large)

theorem wpos : 0<width n R := evenBlock_pos _ _ (BlockClass.blockQ_pos p.Rpos) p.enough

theorem room :
    ((BlockClass.classBound R+1:Nat):Rat)*(width n R:Rat)≤BlockClass.theta R*(n:Rat) :=
  BlockClass.block_room R n p.Rpos
end Scale

structure Accepted (F : Family m) (n R : Nat) (L : List (Fin m)) : Prop where
  lower : ∀ i∈L,(n:Rat)/2≤((F i).size:Rat)
  upper : ∀ i∈L,(F i).size≤2*n
  cores : ∀ i∈L,(F i).coreCount≤coreBudget n R

/-- The actual global IDs, under the same local relabeling for guests and
hosts. Payment and reserve refer to this exact list, not a representative. -/
structure Row (F : Family m) (n R : Nat) (δ : Rat) (B : List (Fin m)) where
  len : B.length=width n R
  key : BlockClass.Code
  same : ∀ i,BlockClass.code (BlockClass.originalBlock F B len) R n i=key
  paid : SettledBlock (BlockClass.originalBlock F B len) δ

structure Roster (F : Family m) (n R : Nat) (δ : Rat) (L : List (Fin m)) where
  blocks : List (List (Fin m))
  debris : List (Fin m)
  distinct : (blocks.flatten++debris).Nodup
  cover : (blocks.flatten++debris).Perm L
  fine : debris.length≤BlockClass.classBound R*(width n R-1)
  strict : debris.length<BlockClass.classBound R*width n R
  small : ((debris.length+width n R:Nat):Rat)≤BlockClass.theta R*(n:Rat)
  rows : ∀ B∈blocks,Row F n R δ B

theorem prepare (p : Scale n R δ) (F : Family m) (L : List (Fin m))
    (nd : L.Nodup) (w : Accepted F n R L) : Nonempty (Roster F n R δ L) := by
  have ready (i : Fin m) (im : i∈L) : 2≤(F i).size ∧ (F i).size≤2*n := by
    refine ⟨Rat.natCast_le_natCast.mp ?_,w.upper i im⟩
    have h : (4:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr p.packed.bounds.2.2.2.2
    have j:=w.lower i im
    push_cast
    grind
  obtain ⟨C,D,distinct,cover,fine,strict,all⟩ :=
    BlockClass.allocate_original_classes F L nd R n p.Rpos p.npos p.enough ready
  have cost : D.length+width n R≤(BlockClass.classBound R+1)*width n R := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.le_of_lt strict) _
  have cap := Rat.natCast_le_natCast.mpr cost
  rw [Rat.natCast_mul] at cap
  refine ⟨⟨C,D,distinct,cover,fine,strict,Rat.le_trans cap p.room,fun B bm => Classical.choice ?_⟩⟩
  obtain ⟨len,key,same⟩ := all B bm
  have label (i : Fin (width n R)) : B.get (Fin.cast len.symm i)∈L :=
    cover.mem_iff.mp (List.mem_append_left D (List.mem_flatten_of_mem bm (List.get_mem _ _)))
  obtain ⟨done⟩ := settle_even p.big p.many p.slack p.budget p.large
    (BlockClass.originalBlock F B len) key same (fun i => w.lower _ (label i))
      (fun i => w.upper _ (label i)) (fun i => w.cores _ (label i))
  exact ⟨⟨len,key,same,done⟩⟩

end BHPT.SmallCore.Regular
