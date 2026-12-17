module
public import BHPT.AtomBallBounds

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble

/-- Literal tuples of possible images of the currently free
positions. This is a symbolic count; no host order is scanned. -/
def labelTuples (v : Nat) : Nat→List (List (Fin v))
  | 0 => [[]]
  | d+1 => (List.finRange v).flatMap (fun x => (labelTuples v d).map (List.cons x))

theorem label_tuple_count (v d : Nat) : (labelTuples v d).length=v^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [labelTuples,List.length_flatMap,List.length_map,ih,DegreeLedger.sum_map_const,List.length_finRange]
    rw [Nat.pow_succ,Nat.mul_comm]

theorem label_tuple_length {v d : Nat} {T : List (Fin v)} (h : T∈labelTuples v d) :
    T.length=d := by
  induction d generalizing T with
  | zero => obtain rfl := List.mem_singleton.mp h; rfl
  | succ d ih =>
    obtain ⟨x,hx,u⟩ := List.mem_flatMap.mp h
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp u
    rw [List.length_cons,ih hR]

theorem label_tuple_complete {v : Nat} (T : List (Fin v)) :
    T∈labelTuples v T.length := by
  induction T with
  | nil => exact List.mem_singleton.mpr rfl
  | cons x T ih =>
    exact List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨T,ih,rfl⟩⟩

def shortHistories (v m : Nat) : List (List (Fin v)) :=
  (List.range (m+1)).flatMap (labelTuples v)

theorem short_history_mem {v m : Nat} (T : List (Fin v)) (small : T.length≤m) :
    T∈shortHistories v m :=
  List.mem_flatMap.mpr ⟨T.length,List.mem_range.mpr (by omega),label_tuple_complete T⟩

def anyAt (j : Nat) (allowed : Fin v→Bool) (T : List (Fin v)) : Bool :=
  (T[j]?).any allowed

theorem sum_if_const_nat (L : List β) (p : β→Bool) (a : Nat) :
    (L.map fun x => if p x then a else 0).sum=(L.countP p)*a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases h : p x <;>
    simp [h,ih,Nat.add_mul,Nat.add_comm]

/-- Prescribing one of d free coordinates kills one complete
power of host order, even if any label in a fixed near-set is
permitted rather than a single label. -/
theorem tuple_coordinate_count (v d j : Nat) (h : j<d) (allowed : Fin v→Bool) :
    (labelTuples v d).countP (anyAt j allowed)=((List.finRange v).countP allowed)*v^(d-1) := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    simp only [labelTuples,Nat.succ_sub_one,List.countP_flatMap,List.countP_map,Function.comp_def]
    cases j with
    | zero =>
      have e (x : Fin v) (_ : x∈List.finRange v) :
          (labelTuples v d).countP (fun T => anyAt 0 allowed (x::T))=
            if allowed x then v^d else 0 := by
        unfold anyAt
        cases h : allowed x <;> simp [h,label_tuple_count]
      rw [List.map_congr_left e,sum_if_const_nat]
    | succ j =>
      have lt : j<d := by omega
      have d0 : 0<d := by omega
      have e (x : Fin v) (_ : x∈List.finRange v) :
          (labelTuples v d).countP (fun T => anyAt (j+1) allowed (x::T))=
            ((List.finRange v).countP allowed)*v^(d-1) := ih j lt
      rw [List.map_congr_left e,DegreeLedger.sum_map_const,List.length_finRange]
      have p : v^d=v^(d-1)*v := by conv => lhs; rw [show d=d-1+1 by omega,Nat.pow_succ]
      rw [p]
      ac_rfl

theorem countp_list_or (L : List β) (p q : β→Bool) :
    L.countP (fun x => p x || q x)≤L.countP p+L.countP q := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases pp : p x <;> cases qq : q x <;> simp only [List.countP_cons,pp,qq,Bool.false_or,Bool.true_or]
    all_goals omega

/-- A finite set of possible local coordinates may explain a read.
No tuple can be charged more than its incidences, so at most the
sum of one-coordinate counts is read. -/
theorem tuple_union_read_count (v d : Nat) (A : List (Nat×(Fin v→Bool)))
    (small : ∀ u∈A,u.1<d) :
    (labelTuples v d).countP (fun T => A.any (fun s => anyAt s.1 s.2 T))≤
      (A.map (fun s => ((List.finRange v).countP s.2)*v^(d-1))).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    have e := tuple_coordinate_count v d a.1 (small a (by simp)) a.2
    have r := ih (fun u hu => small u (List.mem_cons_of_mem _ hu))
    have t := countp_list_or (labelTuples v d) (anyAt a.1 a.2)
      (fun T => A.any (fun s => anyAt s.1 s.2 T))
    rw [e] at t
    omega

end BHPT.AtomPrep
