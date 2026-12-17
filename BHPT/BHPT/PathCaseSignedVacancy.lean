module
public import BHPT.AtomBulkFinishVacancyPaid
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! Signed occupancy tests after actual D/E matching. Occupied slot
conditions are expanded, not dropped or treated as independent.
Every summand is an honest native vacancy test on precisely its
tested resource words, with the same common reserve-backed payment. -/

namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.Nibble BHPT.Coins BHPT.Binary

variable {α : Type}

def maskProduct (f : α→Rat) (L R : List α) : Rat :=
  (L.map f).prod*((R.map fun a => 1-f a).prod)

def signedPatterns (R : List α) : List (Bool×List α) :=
  match R with
  | [] => [(true,[])]
  | a::R => signedPatterns R++(signedPatterns R).map (fun x => (!x.1,a::x.2))

theorem signed_length (R : List α) : (signedPatterns R).length=2^R.length := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    simp only [signedPatterns,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem signed_members (R : List α) : ∀ W∈signedPatterns R,W.2.Sublist R := by
  induction R with
  | nil => intro W h; simp only [signedPatterns,List.mem_singleton] at h; subst W; exact .slnil
  | cons a R ih =>
    intro W h
    rcases List.mem_append.mp h with h|h
    · exact (ih W h).cons a
    · obtain ⟨w,w0,rfl⟩ := List.mem_map.mp h
      exact (ih w w0).cons_cons a

def signNum (b : Bool) : Rat := if b then 1 else -1

theorem sign_negate (b : Bool) : signNum (!b)= -signNum b := by cases b <;> decide

theorem signed_product (f : α→Rat) (L R : List α) :
    ((signedPatterns R).map fun W => signNum W.1 * ((L++W.2).map f).prod).sum =
      maskProduct f L R := by
  induction R with
  | nil =>
    simp [signedPatterns,signNum,maskProduct,Rat.add_zero]
  | cons a R ih =>
    simp only [signedPatterns,List.map_append,List.map_map,List.sum_append]
    simp only [Function.comp_def,←List.map_append]
    change (((signedPatterns R).map fun W => signNum W.1 * ((L++W.2).map f).prod).sum +
      ((signedPatterns R).map fun W => signNum (!W.1) * ((L++a::W.2).map f).prod).sum) = _
    have e (W : Bool×List α) :
        signNum (!W.1) * ((L++a::W.2).map f).prod =
        (-f a) * (signNum W.1 * ((L++W.2).map f).prod) := by
      simp only [sign_negate,prod_map_append,List.map_cons,List.prod_cons]
      grind
    rw [List.map_congr_left (fun W _ => e W),rat_sum_map_scale,ih]
    simp only [maskProduct,List.map_cons,List.prod_cons] at *
    grind

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

def signedWatch (L : List (List (BulkSite v g j)×List (BulkSite v g j)))
    (H : List (BulkStar v g)) (pick : Bool) : BulkVacancy S where
  terms := L.flatMap fun pair => ((signedPatterns pair.2).filter (fun z => z.1==pick)).map
    (fun z => pair.1++z.2)
  cover := H

/-- Test value before or after the payment. The same formula is valid
with actual zero/one flags or the stated fractional product forecast. -/
def signedIdeal (L : List (List (BulkSite v g j)×List (BulkSite v g j)))
    (f : BulkSite v g j→Rat) : Rat :=
  (L.map fun a => maskProduct f a.1 a.2).sum

theorem signed_stream (L : List (List α×List α)) (f : α→Rat) :
    ((L.flatMap fun pair => ((signedPatterns pair.2).filter (fun z => z.1)).map
      (fun z => pair.1++z.2)).map (fun z => (z.map f).prod)).sum -
    ((L.flatMap fun pair => ((signedPatterns pair.2).filter (fun z => !z.1)).map
      (fun z => pair.1++z.2)).map (fun z => (z.map f).prod)).sum =
      (L.map fun a => maskProduct f a.1 a.2).sum := by
  induction L with
  | nil => simp [Rat.sub_self]
  | cons a L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    have e := signed_product f a.1 a.2
    have f1 := sum_filter_as_ite (signedPatterns a.2) Prod.fst
      (fun z => ((a.1++z.2).map f).prod)
    have f2 := sum_filter_as_ite (signedPatterns a.2) (fun z => !z.1)
      (fun z => ((a.1++z.2).map f).prod)
    simp only [List.map_map]
    change (((signedPatterns a.2).filter Prod.fst).map (fun z => ((a.1++z.2).map f).prod)).sum + _ -
      ((((signedPatterns a.2).filter fun z => !z.1).map (fun z => ((a.1++z.2).map f).prod)).sum + _) = _
    rw [f1,f2]
    have g (W : List (Bool×List α)) :
        (W.map fun z => if z.1 then ((a.1++z.2).map f).prod else 0).sum -
        (W.map fun z => if !z.1 then ((a.1++z.2).map f).prod else 0).sum =
          (W.map fun z => signNum z.1 * ((a.1++z.2).map f).prod).sum := by
      induction W with
      | nil => simp [Rat.sub_self]
      | cons z W h =>
        have k : (if z.1 then ((a.1++z.2).map f).prod else 0) -
            (if !z.1 then ((a.1++z.2).map f).prod else 0) =
              signNum z.1 * ((a.1++z.2).map f).prod := by
          cases hz : z.1 <;> simp [signNum] <;> grind
        simp only [List.map_cons,List.sum_cons]
        grind
    have h := g (signedPatterns a.2)
    grind

end BHPT.PathCase
