module
public import BHPT.PathCaseEObservers
public import BHPT.PathCaseEQuota

@[expose] public section

/-! Apply the measured E experiment to the two actual diagonal counts
and the eight original flip buckets. The deterministic repair keeps
the true path IDs and both endpoint words. -/

namespace BHPT.PathCase.EFlip
open BHPT.Coins BHPT.Nibble BHPT.SmallCore

theorem word_diag_nonneg (W : SevenWord) (s : Bool) : 0≤W.diag s := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := W
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases s <;> decide

def diagonalObserver (j : Nat) (a : Rat) (a0 : 0≤a) (s : Bool) : Observer j where
  jobs := List.finRange j
  distinct := List.nodup_finRange _
  value := fun _ W => (W.diag s:Rat)
  nonnegative := fun _ W => Rat.intCast_le_intCast.mpr (word_diag_nonneg W s)
  scale := a
  scale0 := a0

def bucketObserver (j : Nat) (a : Rat) (a0 : 0≤a) (b : Bool×Bool×Bool) : Observer j where
  jobs := List.finRange j
  distinct := List.nodup_finRange _
  value := fun _ W => indicator (decide (SwitchTape.triple W=b))
  nonnegative := by
    intro _ W
    by_cases c : SwitchTape.triple W=b <;> simp [indicator,c] <;> grind
  scale := a
  scale0 := a0

theorem intCast_sum {β : Type} (L : List β) (f : β→Int) :
    ((L.map f).sum:Rat) = (L.map fun z => (f z:Rat)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,Rat.intCast_add,ih,List.map_cons,List.sum_cons]

namespace SwitchTape
variable {j g : Nat} (T : SwitchTape j g)

def total (s : Bool) : Int := ((List.finRange j).map fun i => (T.word i).diag s).sum

def fixedWord {a b : Int} {N q : Nat} (R : T.Repair a b N q) (i : Fin j) : SevenWord :=
  if i∈R.flipped then (T.word i).flip else T.word i

def repaired {a b : Int} {N q : Nat} (R : T.Repair a b N q) : SwitchTape j g :=
  ⟨T.fixedWord R,T.guest⟩

theorem same_left {a b : Int} {N q : Nat} (R : T.Repair a b N q) (i : Fin j) :
    ((T.repaired R).word i).leftEnd=(T.word i).leftEnd := by
  by_cases h : i∈R.flipped <;> simp [repaired,fixedWord,h]
theorem same_right {a b : Int} {N q : Nat} (R : T.Repair a b N q) (i : Fin j) :
    ((T.repaired R).word i).rightEnd=(T.word i).rightEnd := by
  by_cases h : i∈R.flipped <;> simp [repaired,fixedWord,h]

private theorem int_map_add {α : Type} (L : List α) (f g : α→Int) :
    (L.map fun a => f a+g a).sum=(L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem int_sum_perm {α : Type} {L R : List α} (h : L.Perm R) (f : α→Int) :
    (L.map f).sum=(R.map f).sum := by
  induction h with
  | nil => rfl
  | cons a k ih => simp [ih]
  | swap a b L => simp [Int.add_left_comm]
  | trans a b ih jh => exact ih.trans jh

private theorem int_filter_sum {α : Type} (L : List α) (f : α→Int) (b : α→Bool) :
    ((L.filter b).map f).sum=(L.map fun a => if b a then f a else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : b a <;> simp [h,ih]

theorem total_repaired {a b : Int} {N q : Nat} (R : T.Repair a b N q) (s : Bool) :
    (T.repaired R).total s = T.total s + T.calls s R.flipped := by
  let W := List.finRange j
  let f (i : Fin j) := (T.word i).flip.diag s-(T.word i).diag s
  let p (i : Fin j) := decide (i∈R.flipped)
  have eq : (W.filter p).Perm R.flipped :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) R.once).mpr
      (fun i => by simp [p])
  have e (i : Fin j) :
      ((T.repaired R).word i).diag s=(T.word i).diag s+(if p i then f i else 0) := by
    by_cases z : i∈R.flipped <;> simp [repaired,fixedWord,p,f,z] <;> omega
  unfold total calls
  rw [List.map_congr_left (fun i _ => e i),int_map_add,←int_filter_sum W f p,int_sum_perm eq f]

end SwitchTape

variable {j g : Nat}

def fromSample (start finish : Fin j→Bool) (guest : Fin j→Fin g) (ω : SideBit j→Bool) :
    SwitchTape j g := ⟨fun i => realizeWord (start i) (finish i) ω i,guest⟩

theorem actual_diag (a : Rat) (a0 : 0≤a) (s : Bool) (start finish : Fin j→Bool)
    (guest : Fin j→Fin g) (ω : SideBit j→Bool) :
    (diagonalObserver j a a0 s).actual start finish ω =
      a*((fromSample start finish guest ω).total s:Rat) := by
  unfold Observer.actual diagonalObserver SwitchTape.total fromSample
  rw [intCast_sum]

theorem actual_bucket (a : Rat) (a0 : 0≤a) (b : Bool×Bool×Bool) (start finish : Fin j→Bool)
    (guest : Fin j→Fin g) (ω : SideBit j→Bool) :
    (bucketObserver j a a0 b).actual start finish ω =
      a*(((fromSample start finish guest ω).buckets b).length:Rat) := by
  unfold Observer.actual bucketObserver SwitchTape.buckets fromSample indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]

/-- Rejoin the literal measured experiment to exact integer diagonal
targets. The input guards involve only the raw sample's two totals
and eight bucket sizes; each numerical budget is separately visible. -/
theorem realize_quotas (T : SwitchTape j g) (minus plus : Int) (N q r t : Nat)
    (parity : (minus-T.total false)%2=(plus-T.total true)%2)
    (measure : potential (minus-T.total false) (plus-T.total true)≤2*N)
    (mass : N<(t+1)*q) (guest : ∀ i,(T.guestStock i).length≤r)
    (supply : ∀ w,N+t*r<(T.buckets w).length) :
    ∃ U : SwitchTape j g, U.guest=T.guest ∧ U.total false=minus ∧ U.total true=plus ∧
      (∀ i,(U.word i).leftEnd=(T.word i).leftEnd ∧ (U.word i).rightEnd=(T.word i).rightEnd) := by
  obtain ⟨R⟩ := T.repair_exact (minus-T.total false) (plus-T.total true) N q r t
    parity measure mass guest supply
  refine ⟨T.repaired R,rfl,?_,?_,fun i => ⟨T.same_left R i,T.same_right R i⟩⟩
  · rw [T.total_repaired R false,R.left]
    omega
  · rw [T.total_repaired R true,R.right]
    omega

end BHPT.PathCase.EFlip
