module
public import BHPT.PathProgramActualEndpointMarks
public import BHPT.PathChestProbePanelTarget

@[expose] public section

/-! Endpoint columns and rows on the actual exterior. The same theorem
both reindexes J0/J1/J2 and supports the aggregate over all three. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.AtomPrep.Parity BHPT.Coins BHPT.Nibble Engine
variable {b g : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}
  {C : Plans B} (E : Exterior C b)
local notation "V" => Fin (hostOrder b)

def allRowEnds (i : Fin g) : List V := (OddActual.tipList (C:=C) i).map (OddActual.image E i)

theorem all_row_ends_nd (i : Fin g) : (allRowEnds E i).Nodup :=
  (List.pairwise_map.mpr ((OddActual.tipList_nd i).imp fun ne eq=>ne (OddActual.image_inj E i eq)))

theorem in_all_row_ends (i : Fin g) (x : V) :
    x∈allRowEnds E i ↔ i∈OddActual.anchored E x := by
  rw [OddActual.anchored_mem]
  exact ⟨fun h=>let ⟨a,_,e⟩:=List.mem_map.mp h;⟨a,e⟩,fun ⟨a,e⟩=>List.mem_map.mpr ⟨a,OddActual.tip_mem i a,e⟩⟩

theorem mark_row_ends_count (i : Fin g) (mark : V→Bool)
    (same : ∀ x,mark x=true↔i∈OddActual.anchored E x) (p : V→Bool) :
    (List.finRange (hostOrder b)).countP (fun x=>mark x && p x)=(allRowEnds E i).countP p := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((all_row_ends_nd E i).filter _)).mpr
  intro x
  simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true_iff,in_all_row_ends,same]

theorem raw_seven_ends (i : Fin g) (short : ∀ a : Fin (C i).count,((C i).kind a).length=7) :
    (rawSeven E i).Perm (allRowEnds E i) := by
  apply (List.perm_ext_iff_of_nodup (rawSeven_simple E i) (all_row_ends_nd E i)).mpr
  intro x
  rw [in_all_row_ends,OddActual.anchored_mem]
  constructor
  · intro hx
    obtain ⟨⟨r,a⟩,ha,m⟩ := List.mem_flatMap.mp hx
    have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp ha).2).1
    change r=i at e
    subst r
    simp only [endsList,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h|h
    · exact ⟨(a,false),h.symm⟩
    · exact ⟨(a,true),h.symm⟩
  · rintro ⟨⟨h,u⟩,eq⟩
    apply List.mem_flatMap.mpr
    refine ⟨⟨i,h⟩,List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨h,List.mem_finRange _,rfl⟩⟩
    · simp [rowSeven,lengthAt,short h]
    · cases u
      · exact List.mem_cons.mpr (.inl eq.symm)
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl eq.symm)))

theorem anchored_count_in_roster (J : List (Fin g)) (nd : J.Nodup)
    (only : ∀ i,i∈OddActual.anchored E x→i∈J) :
    J.countP (fun i=>decide (i∈OddActual.anchored E x))=(OddActual.anchored E x).length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  have d : (OddActual.anchored E x).Nodup := (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup (nd.filter _) d).mpr
  intro i
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨only _ h,h⟩⟩

theorem anchored_count_off_empty (i : Fin g) (x : V) (empty : (C i).count=0) :
    i∉OddActual.anchored E x := by
  rw [OddActual.anchored_mem]
  rintro ⟨⟨h,_⟩,_⟩
  have m := h.isLt
  omega

end BHPT.PathCase.StageG.CPanel
