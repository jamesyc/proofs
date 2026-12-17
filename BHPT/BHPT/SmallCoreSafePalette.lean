module
public import BHPT.SmallCoreSafeNative

@[expose] public section

/-! The deterministic Mixed safe-palette interface. Its block label
list is translated to literal host vertices by a certified embedding. -/
namespace BHPT.SmallCore.SafePairs.Native
variable {l n b : Nat}

def wholeSlots (A : List (Fin l)) (b : Nat) : List (Fin l × Fin b) :=
  A.flatMap fun x => (List.finRange b).map (Prod.mk x)

theorem wholeSlots_length (A : List (Fin l)) (b : Nat) :
    (wholeSlots A b).length=A.length*b := by
  simp only [wholeSlots,List.length_flatMap,List.length_map,List.length_finRange]
  rw [DegreeLedger.sum_map_const,Nat.mul_comm]

theorem wholeSlots_nodup {A : List (Fin l)} (nd : A.Nodup) (b : Nat) :
    (wholeSlots A b).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons x A ih =>
    have h := List.nodup_cons.mp nd
    change (((List.finRange b).map (Prod.mk x))++wholeSlots A b).Nodup
    refine List.nodup_append.mpr ⟨?_,ih h.2,?_⟩
    · apply List.pairwise_map.mpr
      apply (List.nodup_finRange b).imp
      intro a c ne eq
      exact ne (congrArg Prod.snd eq)
    · intro a aMem c cMem eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp aMem
      obtain ⟨y,ym,items⟩ := List.mem_flatMap.mp cMem
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp items
      have e : x=y := congrArg Prod.fst eq
      exact h.1 (e.symm ▸ ym)

/-- A literal layout: no two block positions are the same actual
host vertex. The special/donor labels remain outside its range. -/
structure BlockLayout (l b n : Nat) where
  label : Fin l × Fin b→Fin (hostOrder n)
  injective : ∀ {a c},label a=label c→a=c

namespace BlockLayout
variable (L : BlockLayout l b n)

def palette (A : List (Fin l)) : List (Fin (hostOrder n)) := (wholeSlots A b).map L.label

theorem palette_length (A : List (Fin l)) : (L.palette A).length=A.length*b := by
  simp only [palette,List.length_map,wholeSlots_length]

theorem palette_nodup {A : List (Fin l)} (nd : A.Nodup) : (L.palette A).Nodup :=
  List.pairwise_map.mpr ((wholeSlots_nodup nd b).imp (fun ne eq => ne (L.injective eq)))

theorem palette_origin (A : List (Fin l)) (y : Fin (hostOrder n)) (h : y∈L.palette A) :
    ∃ x∈A,∃ z : Fin b,L.label (x,z)=y := by
  obtain ⟨q,its,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,xm,slot⟩ := List.mem_flatMap.mp its
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp slot
  exact ⟨x,xm,z,rfl⟩

theorem room_after_forbidden (A : List (Fin l)) (nd : A.Nodup) (paid : List (Fin (hostOrder n)))
    (large : 10000*paid.length<10547*n) (physical : 199*n≤100*(l*b))
    (safe : 53*l≤100*A.length) : ∃ y∈L.palette A, y∉paid := by
  have stock := whole_block_room n l b A.length physical safe
  rw [←L.palette_length] at stock
  apply Classical.byContradiction
  intro none
  have incl : L.palette A⊆paid := by
    intro y ym
    apply Classical.byContradiction
    exact fun absent => none ⟨y,ym,absent⟩
  have p := (L.palette_nodup nd).length_le_of_subset incl
  omega

end BlockLayout

/-- Weighted unit-to-physical scaling of Mixed's demand estimate. -/
theorem demand_scale {G : Graph l} {w : Fin G.edges.length→Rat}
    {lo : ∀ e,0≤w e} {hi : ∀ e,w e≤1}
    (C : (nativeShares G w lo hi).Choice)
    (b n : Nat) (bound : 10000000*b≤n) (physical : l*b≤2*n+1)
    (positive : 0<n) (x : Fin l) :
    let S := nativeShares G w lo hi
    (b:Rat)*rowMass ((S.row x).filter C.second) C.incFinal ≤
      (14:Rat)/25*((b:Rat)*rowMass (S.row x) S.incBase)+(1:Rat)/100*(n:Rat) := by
  dsimp only
  let S := nativeShares G w lo hi
  have m := C.second_weight x
  have b0 := Rat.natCast_nonneg (a:=b)
  have a := Rat.mul_le_mul_of_nonneg_left m b0
  have p := Rat.natCast_le_natCast.mpr bound
  have q := Rat.natCast_le_natCast.mpr physical
  have xle : (S.row x).length≤l := by
    rw [row_degree G]
    exact native_row_upper G (w:=w) (lo:=lo) (hi:=hi) x
  have xcap := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right b xle)
  have npos : (1:Rat)≤(n:Rat) := by
    have h : 1≤n := positive
    exact Rat.natCast_le_natCast.mpr h
  push_cast at p q xcap
  change (b:Rat)*rowMass ((S.row x).filter C.second) C.incFinal≤_
  grind

theorem scaled_drift {G : Graph l} {w : Fin G.edges.length→Rat}
    {lo : ∀ e,0≤w e} {hi : ∀ e,w e≤1}
    (C : (nativeShares G w lo hi).Choice)
    (b n d : Nat) (positive : 0<d) (bound : 400*d*b≤n) (x : Fin l) :
    let S := nativeShares G w lo hi
    let before := (b:Rat)*rowMass (S.row x) S.incBase
    let after := (b:Rat)*rowMass (S.row x) C.incFinal
    before-(n:Rat)/(10000*(d:Rat))≤after ∧ after≤before+(n:Rat)/(10000*(d:Rat)) := by
  dsimp only
  have m := C.row_drift x
  have b0 := Rat.natCast_nonneg (a:=b)
  have a := Rat.mul_le_mul_of_nonneg_left m.1 b0
  have c := Rat.mul_le_mul_of_nonneg_left m.2 b0
  have p := Rat.natCast_le_natCast.mpr bound
  have d0 : (0:Rat)<(d:Rat) := Rat.natCast_lt_natCast.mpr positive
  have dp : (0:Rat)<10000*(d:Rat) := Rat.mul_pos (by decide) d0
  push_cast at p
  have v : (b:Rat)/25≤(n:Rat)/(10000*(d:Rat)) := by
    apply le_div_from_mul dp
    grind
  grind

end BHPT.SmallCore.SafePairs.Native
