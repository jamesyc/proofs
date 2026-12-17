module
public import BHPT.AtomDecompALplan

@[expose] public section

/-! Erase the prescription of a marked site, but never the
prescription of its parent. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat}

theorem erase_blank (m : Flags) (n : Nat) :
    erase m (List.replicate n (none : Option (Fin v)))=List.replicate n none := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,erase,ih]
    simp

theorem pins_blank (n : Nat) : pins (List.replicate n (none : Option (Fin v)))=[] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,pins,List.filterMap_cons,id_eq] using ih

theorem erase_single (m : Flags) (n i : Nat) (y : Fin v) (inside : i<n) :
    erase m (single n i y)=if m i then List.replicate n none else single n i y := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [single,erase,erase_blank,List.replicate_succ]
      cases m 0 <;> rfl
    | succ i =>
      rw [single,erase,ih (later m) i (by omega),List.replicate_succ]
      simp only [later,ite_self]
      by_cases tag : m (i+1)=true <;> simp only [tag,Bool.false_eq_true,ite_true,ite_false]

theorem erase_double (m : Flags) (n i j : Nat) (y z : Fin v)
    (rise : i<j) (inside : j<n) (unmarked : m j=false) :
    erase m (double n i j y z)=if m i then single n j z else double n i j y z := by
  induction n generalizing i j m with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        rw [double,erase,single,erase_single _ _ _ _ (by omega),
          ite_eq_right (show ¬later m j=true by rw [later,unmarked];decide)]
        cases m 0 <;> rfl
      | succ i =>
        rw [double,erase,single,ih (later m) i j (by omega) (by omega) unmarked]
        simp only [later,ite_self]
        by_cases tag : m (i+1)=true <;> simp only [tag,Bool.false_eq_true,ite_true,ite_false]

end BHPT.AtomPrep.Spur
