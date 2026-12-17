module
public import BHPT.PathCaseMultiplicityUnion
public import BHPT.AtomTraceLaw
public import BHPT.AtomTupleCounting

@[expose] public section

/-! The date union has exactly J^k alternatives, not J^k independently
chosen successful histories. Each demanded atom occurrence is billed
once at the round matching its date. -/
namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble
variable {k J : Nat}

def dateAt (D : List (Fin J)) (h : D.length=k) (i : Fin k) : Fin J :=
  D.get (Fin.cast h.symm i)

def datePlaces (D : List (Fin J)) (h : D.length=k) (j : Fin J) : List (Fin k) :=
  (List.finRange k).filter (fun i=>decide (dateAt D h i=j))

theorem dates_complete (ok : Fin k→Fin J→Bool) (can : ∀ i,∃ j,ok i j=true) :
    ∃ D∈labelTuples J k,∃ h : D.length=k,
      ∀ j,∀ i∈datePlaces D h j,ok i j=true := by
  classical
  let d := fun i => Classical.choose (can i)
  let D := List.ofFn d
  have len : D.length=k := List.length_ofFn
  have inD : D∈labelTuples J k := len ▸ label_tuple_complete D
  refine ⟨D,inD,len,?_⟩
  intro j i hi
  have eq : dateAt D len i=d i := by
    rw [dateAt,List.get_eq_getElem]
    simp only [D,List.getElem_ofFn,Fin.val_cast]
  have hit := of_decide_eq_true (List.mem_filter.mp hi).2
  rw [eq] at hit
  have ready := Classical.choose_spec (can i)
  exact hit ▸ ready

theorem date_places_sum (D : List (Fin J)) (h : D.length=k) :
    ((List.finRange J).map fun j=>(datePlaces D h j).length).sum=k := by
  let f (j : Fin J) (i : Fin k) : Rat := if dateAt D h i=j then 1 else 0
  have each (j : Fin J) : ((datePlaces D h j).length:Rat)=
      ((List.finRange k).map (f j)).sum := by
    calc
      _ = (((datePlaces D h j).map (fun _=>(1:Rat))).sum) := by rw [rat_sum_const,Rat.mul_one]
      _ = _ := by rw [datePlaces,sum_filter_as_ite]; simp [f]
  have one (i : Fin k) : ((List.finRange J).map (fun j=>f j i)).sum=1 := by
    let d := dateAt D h i
    have e : (fun j=>f j i)=(fun j => (1:Rat)*indicator (decide (j=d))) := by
      funext j
      simp [f,d,Eq.comm,indicator,Rat.one_mul]
    rw [e,observe_single_site]
  apply Rat.natCast_inj.mp
  rw [PinColor.cast_sum_nat,List.map_map]
  change ((List.finRange J).map (fun j=>((datePlaces D h j).length:Rat))).sum=(k:Rat)
  rw [List.map_congr_left (fun j _=>each j),rat_sum_map_swap,
    List.map_congr_left (fun i _=>one i),rat_sum_const,List.length_finRange,Rat.mul_one]

end BHPT.PathCase
