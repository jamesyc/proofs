module
public import BHPT.AtomDecompNtotal

@[expose] public section

/-! The two distinct kinds of original contacts. "primary" selects
the actual first index of the oriented row; "secondary" selects the
other index, if it survived the crop. -/
namespace BHPT.AtomPrep
open Decomp

inductive Face where
  | primary
  | secondary

namespace AtomDecomposition.Expansion
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (R : D.Expansion)

noncomputable def chosen (i) (a : Fin D.jobs.length) (p : Fin (F i).order) : Bool :=
  decide ((D.gates i a)[(R.origin a).primary]?=some p)

noncomputable def port (i) (u : Face) (a : Fin D.jobs.length) : List (Fin (F i).order) :=
  match u with
  | .primary => (D.gates i a).filter (R.chosen i a)
  | .secondary => (D.gates i a).filter (fun p => !R.chosen i a p)

theorem port_subset (i u a) : R.port i u a⊆D.gates i a := by
  cases u <;> exact fun _ m => (List.mem_filter.mp m).1

theorem port_nodup (i u a) : (R.port i u a).Nodup := by
  cases u <;> exact (D.gates_nodup i a).filter _

theorem no_contact {i a} (outside : ¬D.here i a) (u) : R.port i u a=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p m
  obtain ⟨A,e,_⟩ := D.gates_at (R.port_subset i u a m)
  exact outside (show (D.job a).1=i from congrArg Sigma.fst e)

theorem primary_iff (a p) :
    p∈R.port (D.job a).1 .primary a ↔ R.Primary a p := by
  have e : D.gates (D.job a).1 a=(D.job a).2.fixed :=
    D.gates_eq (A:=(D.job a).2) rfl
  rw [port,List.mem_filter,chosen,decide_eq_true_eq,e,List.getElem?_eq_some_iff]
  exact ⟨And.right,fun h => ⟨by obtain ⟨b,rfl⟩ := h; exact List.get_mem _ ⟨_,b⟩,h⟩⟩

theorem secondary_iff (a p) :
    p∈R.port (D.job a).1 .secondary a ↔ p∈(D.job a).2.fixed ∧ ¬ R.Primary a p := by
  have e : D.gates (D.job a).1 a=(D.job a).2.fixed :=
    D.gates_eq (A:=(D.job a).2) rfl
  rw [port,List.mem_filter,chosen,Bool.not_eq_true',decide_eq_false_iff_not,e,
    List.getElem?_eq_some_iff]
  exact Iff.rfl

theorem primary_get (a) (p : Fin (D.job a).2.fixed.length) :
    (D.job a).2.fixed.get p∈R.port (D.job a).1 .primary a ↔ p.val=(R.origin a).primary := by
  rw [R.primary_iff]
  exact ⟨fun ⟨_,e⟩ => congrArg Fin.val (get_inj (D.job a).2.fixedDistinct e.symm),
    fun e => ⟨e ▸ p.isLt,congrArg _ (Fin.ext e.symm)⟩⟩

theorem secondary_get (a) (p : Fin (D.job a).2.fixed.length) :
    (D.job a).2.fixed.get p∈R.port (D.job a).1 .secondary a ↔ p.val≠(R.origin a).primary := by
  rw [R.secondary_iff,←R.primary_iff,R.primary_get]
  exact ⟨And.right,fun ne => ⟨List.get_mem _ _,ne⟩⟩

theorem primary_small (i a) : (R.port i .primary a).length≤1 := by
  apply length_one (R.port_nodup i .primary a)
  intro p hp q hq
  exact Option.some.inj ((of_decide_eq_true (List.mem_filter.mp hp).2).symm.trans
    (of_decide_eq_true (List.mem_filter.mp hq).2))

theorem port_small (i u a) : (R.port i u a).length≤1 := by
  cases u with
  | primary => exact R.primary_small i a
  | secondary =>
    by_cases hi : D.here i a
    · unfold here at hi
      subst i
      let U := (D.job a).1
      change (R.port U .secondary a).length≤1
      have split : (R.port U .primary a).length+(R.port U .secondary a).length=
          (D.gates U a).length :=
        ForestRoutes.filter_split_count _ (R.chosen U a)
      have t := D.gates_two U a
      have e : D.gates U a=(D.job a).2.fixed := D.gates_eq (A:=(D.job a).2) rfl
      by_cases h : 0<(D.job a).2.fixed.length
      · have m : (D.job a).2.fixed.get ⟨_,(R.origin a).index h⟩ ∈R.port U .primary a :=
          (R.primary_get a _).mpr rfl
        have q := List.length_pos_of_mem m
        omega
      · rw [e] at split
        omega
    · rw [R.no_contact hi]; exact Nat.zero_le _

/-- The secondary anchor is always a true later activation. -/
theorem later {i a q} (h : q∈R.port i .secondary a) :
    q∈(D i).newOrder ∧ ∃ p∈R.port i .primary a,p∈(D i).bridge q := by
  by_cases hi : D.here i a
  · unfold here at hi
    subst i
    obtain ⟨s,rfl⟩ := List.mem_iff_get.mp ((R.secondary_iff _ _).mp h).1
    have b := (R.origin a).index (Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt)
    have ne := (R.secondary_get a s).mp h
    obtain ⟨v,u⟩ := R.primaryFirst a b s (fun e => ne (congrArg Fin.val e))
    exact ⟨v,_,(R.primary_get a ⟨_,b⟩).mpr rfl,u⟩
  · rw [R.no_contact hi] at h
    cases h

theorem physical_port (label : (i : Fin g)→Fin (F i).order→Fin v)
    (slot : Fin g→Fin v→Bool) (edge : Edge v→Bool) (a)
    (p : Fin (R.table label slot edge a).fixed) :
    let i := (D.job a).1
    let pos := if p.val=(R.rooted label slot edge a).primary then Face.primary else Face.secondary
    (R.table label slot edge a).anchor p∈(R.port i pos a).map (label i) := by
  dsimp only
  refine List.mem_map.mpr ⟨(D.job a).2.fixed.get p,?_,rfl⟩
  split
  · exact (R.primary_get a p).mpr ‹_›
  · exact (R.secondary_get a p).mpr ‹_›

end AtomDecomposition.Expansion
end BHPT.AtomPrep
