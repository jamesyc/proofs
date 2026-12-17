module
public import BHPT.PathProgramSevenCensus
public import BHPT.PathCFromRealB

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)

def dOwner (i : Fin (U.middle n)) : Fin g := A.rows.first.get (Fin.cast A.first.symm i)
def fOwner (i : Fin (U.long n)) : Fin g := A.rows.second.get (Fin.cast A.second.symm i)

private theorem cast_roster (L : List (Fin g)) (j : Nat) (e : L.length=j) :
    (List.finRange j).map (fun i=>L.get (Fin.cast e.symm i))=L := by
  subst j
  exact get_list L

theorem dOwner_list : (List.finRange (U.middle n)).map (A.dOwner)=A.rows.first :=
  cast_roster A.rows.first (U.middle n) A.first

theorem fOwner_list : (List.finRange (U.long n)).map (A.fOwner)=A.rows.second :=
  cast_roster A.rows.second (U.long n) A.second

theorem dOwner_mem (i : Fin (U.middle n)) : A.dOwner i∈A.rows.first := by exact List.get_mem ..
theorem fOwner_mem (i : Fin (U.long n)) : A.fOwner i∈A.rows.second := by exact List.get_mem ..

theorem dOwner_inj : Function.Injective A.dOwner := by
  have h := A.firstUnique
  intro i j e
  apply Fin.ext
  exact h.getElem_inj.mp (by simpa only [dOwner,List.get_eq_getElem,Fin.val_cast] using e)

theorem fOwner_inj : Function.Injective A.fOwner := by
  have h := A.secondUnique
  intro i j e
  apply Fin.ext
  exact h.getElem_inj.mp (by simpa only [fOwner,List.get_eq_getElem,Fin.val_cast] using e)

theorem dOwner_apart (i : Fin (U.middle n)) (a : Fin (U.long n)) : A.dOwner i≠A.fOwner a := by
  have d := List.nodup_append.mp (List.nodup_append.mp A.rows.distinct).1
  exact fun e=> d.2.2 _ (A.dOwner_mem i) _ (A.fOwner_mem a) e

theorem source_cover (a : CropAddress A.C) : lengthAt a=7 ∨
    (lengthAt a=11 ∧ ((∃ i,A.dOwner i=a.1) ∨ (∃ i,A.fOwner i=a.1))) := by
  have size : 0<A.rows.amount a.1 := (A.counts a.1).1 ▸ Nat.zero_lt_of_lt a.2.isLt
  have active := A.rows.active size
  rcases List.mem_append.mp active with h|h
  · rcases List.mem_append.mp h with p|p
    · refine .inr ⟨?_,.inl ?_⟩
      · unfold lengthAt
        rw [(A.counts a.1).2 a.2,(A.rows.in_first p).2]
        rfl
      · rw [←A.dOwner_list] at p
        simpa only [List.mem_map,List.mem_finRange,true_and] using p
    · refine .inr ⟨?_,.inr ?_⟩
      · unfold lengthAt
        rw [(A.counts a.1).2 a.2,(A.rows.in_second p).2]
        rfl
      · rw [←A.fOwner_list] at p
        simpa only [List.mem_map,List.mem_finRange,true_and] using p
  · exact .inl ((A.actual_seven_length_iff a).mpr h)

def launch_from_inventory
    (I : Exterior A.C n) (o : Fin (hostOrder n)) (raw : Fin g→Fin (hostOrder n)→Bool)
    (hall : OddHallInput I o raw)
    (crop : OddCropInput hall A.rows.first) (guests : g≤2*hostOrder n)
    (f2 : 2≤U.long n) : StageBLaunch U I o raw A.dOwner A.fOwner := by
  have h : A.rows.first=(List.finRange (U.middle n)).map A.dOwner := A.dOwner_list.symm
  have bn : 1≤n := by have := (U.slots A.big).2.2.2.2.2;omega
  refine ⟨hall,h ▸ crop,guests,A.big,bn,@A.dOwner_inj,@A.fOwner_inj,A.dOwner_apart,?_,?_,A.source_cover,?_,?_,f2⟩
  · intro i a
    unfold lengthAt
    rw [(A.counts _).2 a,(A.rows.in_first (A.dOwner_mem i)).2]
    rfl
  · intro i a
    unfold lengthAt
    rw [(A.counts _).2 a,(A.rows.in_second (A.fOwner_mem i)).2]
    rfl
  · intro i
    exact (A.counts _).1.trans ((A.rows.in_first (A.dOwner_mem i)).1.trans
      (A.keep.2.1.trans (U.row_sizes A.big).2.2.2.2.2.symm))
  · intro i
    exact (A.counts _).1.trans ((A.rows.in_second (A.fOwner_mem i)).1.trans A.second)

end BHPT.AtomPrep.Parity.PathOpening
