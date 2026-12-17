module
public import BHPT.SmallCorePairEstimates

@[expose] public section

/-! Actual per-block incidence lists for the first kind. Each selected
copy is exactly the first endpoint of its own original pair. -/
namespace BHPT.SmallCore.SafePairs.Shares

open Pairs
variable {l p : Nat} (S : Shares l p)

def incBase : Fin (p+p)→Rat := Fin.addCases S.low S.high

def row (x : Fin l) : List (Fin (p+p)) :=
  bucket (List.finRange (p+p)) S.pairs.incidence.right x

def isSmall (a : Fin (p+p)) : Bool := S.small (S.pairs.incidence.left a)

def smallRow (x : Fin l) : List (Fin (p+p)) := (S.row x).filter S.isSmall

theorem smallRow_length (x : Fin l) : (S.smallRow x).length=S.pairs.smallDegree S.small x := by
  have h := S.pairs.incidence_right_mass S.small x
  change mass (S.row x) (incidenceNumerator S.small)=_ at h
  have hn : incidenceNumerator S.small = fun a => if S.isSmall a then 1 else 0 := by
    funext a
    refine Fin.addCases ?_ ?_ a <;> intro e <;>
      simp only [incidenceNumerator,isSmall,Pairs.incidence,Fin.addCases_left,Fin.addCases_right,id_eq]
  rw [hn] at h
  have eq := DegreeLedger.sum_filter_as_weight (S.row x) S.isSmall (fun _ => (1:Nat))
  change mass (S.smallRow x) (fun _ => 1)=mass (S.row x) (fun a => if S.isSmall a then 1 else 0) at eq
  rw [mass_const,Nat.one_mul] at eq
  exact eq.trans h

theorem incBase_small (a : Fin (p+p)) (hs : S.isSmall a=true) :
    (12:Rat)/25≤S.incBase a ∧ S.incBase a≤(13:Rat)/25 := by
  revert hs
  refine Fin.addCases ?_ ?_ a
  · intro e h
    simp only [isSmall,Pairs.incidence,Fin.addCases_left,id_eq] at h
    simpa only [incBase,Fin.addCases_left] using (S.small_iff e).mp h
  · intro e h
    simp only [isSmall,Pairs.incidence,Fin.addCases_right,id_eq] at h
    have a := (S.small_iff e).mp h
    simp only [incBase,Fin.addCases_right,high]
    grind

namespace Choice
variable {S : Shares l p} (C : S.Choice)

def incFinal : Fin (p+p)→Rat := Fin.addCases C.lowFinal C.highFinal

def incFirst : Fin (p+p)→Bool := Fin.addCases C.firstLow (fun e => !C.firstLow e)

theorem selected_small_first (a : Fin (p+p)) :
    a∈C.half.K ↔ S.isSmall a=true ∧ C.incFirst a=true := by
  refine Fin.addCases ?_ ?_ a
  · intro e
    simp only [isSmall,Pairs.incidence,Fin.addCases_left,id_eq,incFirst]
    have memiff : e.castAdd p∈C.half.K ↔ Pairs.lowFirst C.half.K e=true :=
      Iff.of_eq decide_eq_true_eq.symm
    rw [memiff]
    cases h : S.small e
    · simp [(C.half.no_non_small e h).1]
    · simp [firstLow,h]
  · intro e
    simp only [isSmall,Pairs.incidence,Fin.addCases_right,id_eq,incFirst]
    have memiff : e.natAdd p∈C.half.K ↔ Pairs.highFirst C.half.K e=true :=
      Iff.of_eq decide_eq_true_eq.symm
    rw [memiff]
    cases h : S.small e
    · simp [(C.half.no_non_small e h).2]
    · have eq := C.half.first_exactly_one e h
      simp only [h,true_and,firstLow,ite_true]
      cases a : Pairs.lowFirst C.half.K e <;> cases b : Pairs.highFirst C.half.K e <;>
        simp [a,b] at eq ⊢

theorem small_final (a : Fin (p+p)) (h : S.isSmall a=true) :
    C.incFinal a = if C.incFirst a then S.incBase a-(1:Rat)/25 else S.incBase a+(1:Rat)/25 := by
  revert h
  refine Fin.addCases ?_ ?_ a
  · intro e on
    have hs : S.small e=true := by simpa only [isSmall,Pairs.incidence,Fin.addCases_left,Fin.addCases_right,id_eq] using on
    simp [incFinal,incBase,incFirst,lowFinal,hs]
  · intro e on
    have hs : S.small e=true := by simpa only [isSmall,Pairs.incidence,Fin.addCases_left,Fin.addCases_right,id_eq] using on
    simp only [incFinal,incBase,incFirst,Fin.addCases_right,highFinal,high,lowFinal,hs,ite_true]
    cases C.firstLow e <;> simp only [Bool.false_eq_true,ite_true,ite_false,
      Bool.not_false,Bool.not_true] <;> grind

theorem small_first_count (x : Fin l) :
    (((S.smallRow x).filter C.incFirst).length)=
    (bucket C.half.K S.pairs.incidence.right x).length := by
  let A := (S.smallRow x).filter C.incFirst
  let B := bucket C.half.K S.pairs.incidence.right x
  have eq (e : Fin (p+p)) : e∈A↔e∈B := by
    simp only [A,B,smallRow,row,List.mem_filter,mem_bucket,List.mem_finRange,true_and]
    rw [C.selected_small_first e]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨b,c⟩,a⟩
    · rintro ⟨⟨b,c⟩,a⟩
      exact ⟨⟨a,b⟩,c⟩
  have ndA : A.Nodup := (((List.nodup_finRange _).filter _).filter _).filter _
  have ndB : B.Nodup := C.half.distinct.filter _
  exact Nat.le_antisymm (ndA.length_le_of_subset (fun e h => (eq e).mp h))
    (ndB.length_le_of_subset (fun e h => (eq e).mpr h))

theorem small_counts_balance (x : Fin l) :
    let f := ((S.smallRow x).filter C.incFirst).length
    let c := ((S.smallRow x).filter fun a => !C.incFirst a).length
    f≤c+1 ∧ c≤f+1 := by
  dsimp only
  have h := C.half.balance_error x
  dsimp only at h
  rw [←S.smallRow_length x,←C.small_first_count x] at h
  have finish := Graph.length_filter_split (S.smallRow x) C.incFirst
  omega

theorem small_second_bound (x : Fin l) :
    rowMass ((S.smallRow x).filter fun a => !C.incFirst a) C.incFinal ≤
      (14:Rat)/25*rowMass (S.smallRow x) S.incBase+(168:Rat)/625 := by
  have bound := first_kind_weight (S.smallRow x) C.incFirst S.incBase
    (fun a am => S.incBase_small a (List.mem_filter.mp am).2) (C.small_counts_balance x).2
  apply Rat.le_trans _ bound
  apply rowMass_le
  intro a am
  have h := List.mem_filter.mp am
  have hs := (List.mem_filter.mp h.1).2
  have select : C.incFirst a=false := by
    cases q : C.incFirst a
    · rfl
    · have impossible := h.2
      simp [q] at impossible
  rw [C.small_final a hs,select]
  exact Rat.le_refl

end Choice
end BHPT.SmallCore.SafePairs.Shares
