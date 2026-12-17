module
public import BHPT.SmallCoreCopyChunkLedger
public import BHPT.SmallCoreExpansion

@[expose] public section

/-! Deduct precisely D_i untouched regular reserve matchings into the
second graph. The first graph receives every other original copy. -/
namespace BHPT.SmallCore.BipartiteCopies.Reserve

variable {b p k : Nat} {G : BipartiteCopies b b p} (R : G.Reserve k)

def second (R : G.Reserve k) (d : Nat) : List (Fin p) :=
  ((R.layers.matching.take d).flatten).map R.factor.copies.get

def first (R : G.Reserve k) (d : Nat) : List (Fin p) :=
  Hall.without (List.finRange p) (R.second d)

private theorem flatten_take_sublist (A : List (List α)) (n : Nat) :
    (A.take n).flatten.Sublist A.flatten := by
  induction n generalizing A with
  | zero => exact List.nil_sublist _
  | succ n ih =>
    cases A with
    | nil => exact List.Sublist.refl _
    | cons a A =>
      rw [List.take_succ_cons,List.flatten_cons,List.flatten_cons]
      exact (ih A).append_left a

theorem second_nd (d : Nat) : (R.second d).Nodup := by
  apply List.pairwise_map.mpr
  have nd := R.layers.partitions.nodup_iff.mpr (List.nodup_finRange _)
  exact (nd.sublist (flatten_take_sublist R.layers.matching d)).imp (fun ne e =>
    ne (Fin.ext (R.factor.unique.getElem_inj.mp e)))

theorem exact_split (d : Nat) : (R.second d++R.first d).Perm (List.finRange p) :=
  Hall.perm_without (List.nodup_finRange _) (R.second_nd d) (fun _ _ => List.mem_finRange _)

private theorem bucket_flatten (A : List (List α)) (key : α→Fin b) (x : Fin b) :
    (bucket A.flatten key x).length=mass A (fun a => (bucket a key x).length) := by
  unfold bucket mass
  rw [List.filter_flatten,List.length_flatten,List.map_map]
  rfl

private theorem second_bucket (d : Nat) (dFit : d≤k) (key : Fin p→Fin b) (x : Fin b)
    (single : ∀ L∈R.layers.matching,
      (bucket L (key ∘ R.factor.copies.get) x).length=1) :
    (bucket (R.second d) key x).length=d := by
  rw [second,BipartiteCopies.mapped_bucket,bucket_flatten]
  let L := R.layers.matching.take d
  have eq : mass L (fun a => (bucket a (key ∘ R.factor.copies.get) x).length)=mass L (fun _ => 1) := by
    unfold mass
    exact congrArg List.sum (List.map_congr_left (fun a m => single a (List.take_subset _ _ m)))
  change _=d
  rw [eq,mass_const,Nat.one_mul,List.length_take,R.layers.number,Nat.min_eq_left dFit]

theorem second_regular (d : Nat) (dFit : d≤k) :
    (∀ x,(G.restrict (R.second d)).leftDegree x=d) ∧
    (∀ x,(G.restrict (R.second d)).rightDegree x=d) := by
  constructor
  · intro x
    rw [G.restrict_left]
    exact R.second_bucket d dFit G.left x (fun a m => R.layers.leftOnce a m x)
  · intro x
    rw [G.restrict_right]
    exact R.second_bucket d dFit G.right x (fun a m => R.layers.rightOnce a m x)

private theorem bucket_split (d : Nat) (key : Fin p→Fin b) (x : Fin b) :
    (bucket (R.second d) key x).length+(bucket (R.first d) key x).length=
      (bucket (List.finRange p) key x).length := by
  have h := ((R.exact_split d).filter (fun e => decide (key e=x))).length_eq
  simpa only [bucket,List.filter_append,List.length_append] using h

theorem first_degrees (d : Nat) (dFit : d≤k) :
    (∀ x,d+(G.restrict (R.first d)).leftDegree x=G.leftDegree x) ∧
      ∀ x,d+(G.restrict (R.first d)).rightDegree x=G.rightDegree x := by
  constructor
  · intro x
    have z := R.bucket_split d G.left x
    rw [←G.restrict_left,←G.restrict_left,(R.second_regular d dFit).1] at z
    exact z
  · intro x
    have z := R.bucket_split d G.right x
    rw [←G.restrict_right,←G.restrict_right,(R.second_regular d dFit).2] at z
    exact z

theorem second_length (d : Nat) (dFit : d≤k) : (R.second d).length=b*d := by
  let X := List.finRange b
  let H := G.restrict (R.second d)
  have tot := H.left_mass X (List.nodup_finRange _)
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _)),
    List.length_finRange] at tot
  rw [funext (R.second_regular d dFit).1,mass_const,List.length_finRange,Nat.mul_comm d] at tot
  exact tot.symm

theorem first_length (d : Nat) (dFit : d≤k) : (R.first d).length+b*d=p := by
  have h := (R.exact_split d).length_eq
  simpa only [List.length_append,R.second_length d dFit,List.length_finRange,Nat.add_comm] using h

end BHPT.SmallCore.BipartiteCopies.Reserve
