module
public import BHPT.SmallCoreRegularInput
public import BHPT.SmallCoreRegularSupply
public import BHPT.SmallCoreRegularBank

@[expose] public section

namespace BHPT.SmallCore.Regular
variable {F : Family g} {n m R : Nat} {δ β : Rat}

def excluded (F : Family g) (m : Nat) (D : List (Fin g)) : List (Fin (m+1)) :=
  (List.finRange (m+1)).filter (fun x => decide (x∈D.map (slot F m)))

def kept (F : Family g) (m : Nat) (D : List (Fin g)) : List (Fin (m+1)) :=
  (List.finRange (m+1)).filter (fun x => !decide (x∈D.map (slot F m)))

theorem excluded_iff (F : Family g) (m : Nat) (D : List (Fin g)) (x : Fin (m+1)) :
    x∈excluded F m D ↔ ∃ i∈D, slot F m i=x := by
  simp [excluded]

theorem kept_iff (F : Family g) (m : Nat) (D : List (Fin g)) (x : Fin (m+1)) :
    x∈kept F m D ↔ ∀ i,slot F m i=x→i∉D := by
  simp only [kept,List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',
    decide_eq_false_iff_not,List.mem_map]
  exact ⟨fun h i e a => h ⟨i,a,e⟩,fun h ⟨i,a,e⟩ => h i e a⟩

theorem all_labels (F : Family g) (m : Nat) (D : List (Fin g)) :
    (excluded F m D++kept F m D).Perm (List.finRange (m+1)) :=
  List.filter_append_perm _ _

theorem label_count (F : Family g) (m : Nat) (D : List (Fin g)) :
    (kept F m D).length+(excluded F m D).length=m+1 := by
  have h := (all_labels F m D).length_eq
  rw [List.length_append,List.length_finRange,Nat.add_comm] at h
  exact h

theorem excluded_le (F : Family g) (m : Nat) (D : List (Fin g)) :
    (excluded F m D).length≤D.length := by
  have sub : excluded F m D ⊆ D.map (slot F m) :=
    fun {x} h => List.mem_map.mpr ((excluded_iff F m D x).mp h)
  have nd : (excluded F m D).Nodup := (List.nodup_finRange _).filter _
  simpa using nd.length_le_of_subset sub

/-- d bounds the number of original *guests* which trigger bin exclusion.
The coalescing of several such guests in a single bin only improves it. -/
structure Room (n m R : Nat) (δ β : Rat) (p d : Nat) : Prop where
  scale : Scale n R δ
  total : m+1+p=2*n+1
  thin : 40*BlockClass.theta R≤β
  tiny : 2*β≤1
  sparse : ((d+p:Nat):Rat)+BlockClass.theta R*(n:Rat)≤β*(n:Rat)

variable {p d : Nat}

theorem Room.supply (r : Room n m R δ β p d) (F : Family g) (D : List (Fin g))
    (bound : D.length≤d) :
    n≤(kept F m D).length ∧
    (((excluded F m D).length+p:Nat):Rat)+BlockClass.theta R*(n:Rat)≤β*(n:Rat) := by
  have count := Nat.le_trans (excluded_le F m D) bound
  have ledger := label_count F m D
  have total := r.total
  have n0 := Rat.natCast_pos.mpr r.scale.npos
  have z := Rat.mul_pos (BlockClass.theta_pos r.scale.Rpos) n0
  have cheap := Rat.mul_le_mul_of_nonneg_right r.tiny (Rat.le_of_lt n0)
  have sparse := r.sparse
  have bare : d+p≤n := Rat.natCast_le_natCast.mp (by grind)
  have cmp := Rat.natCast_le_natCast.mpr (Nat.add_le_add_right count p)
  exact ⟨by omega,by grind⟩

/-- The choice certifies every regular row, including every donor bank.
The lengths count original physical labels, not abstract component types. -/
structure Layout (G : Family (m+1)) (F : Family g) (D : List (Fin g))
    (n R : Nat) (δ β : Rat) (p : Nat) (qual : Fin (m+1)→Bool) where
  roster : Roster G n R δ (kept F m D)
  chosen : Choice roster qual (β*(n:Rat))
  bank : Bank chosen.donors
  short : (chosen.donors.flatten.length:Rat)≤(3/2)*β*(n:Rat)
  fringe : ((chosen.donors.flatten.length+roster.debris.length+
    ((excluded F m D).length+p):Nat):Rat)≤3*β*(n:Rat)

namespace Layout
variable {G : Family (m+1)} {D : List (Fin g)} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)

theorem original_labels :
    (excluded F m D++(Z.chosen.donors.flatten++Z.chosen.regular.flatten++Z.roster.debris)).Perm
      (List.finRange (m+1)) :=
  (Z.chosen.exact_cover.append_left _).trans (all_labels F m D)

theorem sizes :
    (excluded F m D).length+Z.chosen.donors.flatten.length+
      Z.chosen.regular.length*width n R+Z.roster.debris.length=m+1 := by
  have h := Z.original_labels.length_eq
  simp only [List.length_append,List.length_finRange,Z.chosen.count] at h
  omega

end Layout
end BHPT.SmallCore.Regular
