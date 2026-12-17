module
public import BHPT.AtomDecompQentropy

@[expose] public section

/-! Whole menu: simultaneous small-set tests for a list of rows.
The fixed number of rows and a possible extra dyadic bit are
charged before applying any concentration estimate. -/
namespace BHPT.AtomPrep.SmallMenu
variable {α : Type} {v k : Nat}

def catalogue (rows : List α) (v k : Nat) :=
  rows.flatMap fun a => (hosts v k).map (Prod.mk a)

theorem catalogue_mem {rows : List α} {a : α} {Y : List (Fin v)} :
    (a,Y)∈catalogue rows v k ↔ a∈rows ∧ Y∈hosts v k := by
  simp [catalogue]

theorem catalogue_size (rows : List α) (v k : Nat) :
    (catalogue rows v k).length=rows.length*(hosts v k).length := by
  simp only [catalogue,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem bits (rows : List α) (v k d m : Nat) (smallRows : rows.length≤2^m) :
    (catalogue rows v k).length≤2^(m+((d+1)*k+v/2^d+1)) := by
  rw [catalogue_size,Nat.pow_add]
  exact Nat.mul_le_mul smallRows (entropy v k d)

theorem budget (rows : List α) (v k e : Nat)
    (density : 5≤e) (width : k≤v/2^(2*e)) (room : (rows.length+1)*2^(2*e)≤v) :
    (catalogue rows v k).length < 2^(v/2^e) := by
  have b := bits rows v k (2*e) rows.length (Nat.le_of_lt (Nat.lt_two_pow_self))
  refine Nat.lt_of_le_of_lt b (Nat.pow_lt_pow_of_lt (by decide) ?_)
  have h : rows.length+1≤v/2^(2*e) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr room
  have p : 0<v/2^(2*e) := by omega
  have j := Nat.mul_le_mul_left (2*e+1) width
  have r := Nat.mul_lt_mul_of_pos_right (strong e density) p
  have top : 2^e*(v/2^(2*e)) ≤ v/2^e := by
    rw [Nat.mul_comm,Nat.two_mul,Nat.pow_add,←Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have m := Nat.lt_of_lt_of_le r top
  rw [Nat.add_mul (2*e) 4] at m
  rw [Nat.add_mul (2*e) 1,Nat.one_mul,Nat.add_mul (2*e) 1,Nat.one_mul] at j
  rw [Nat.add_mul (2*e) 1,Nat.one_mul]
  omega

theorem apply_all (rows : List α) (pred : α→List (Fin v)→Prop)
    (ok : ∀ t∈catalogue rows v k,pred t.1 t.2)
    (a : α) (m : a∈rows) (Y : List (Fin v)) (h : Y.length≤k) :
    pred a (canonical Y) := ok (a,canonical Y) (catalogue_mem.mpr ⟨m,covers Y h⟩)

end BHPT.AtomPrep.SmallMenu
