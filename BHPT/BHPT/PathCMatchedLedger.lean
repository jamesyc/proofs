module
public import BHPT.PathCMatchedSafe
public import BHPT.PathCaseFPartition

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {S : Sweep A}
  {raw : Fin m→Fin (hostOrder b)→Bool} (K : MatchedMenus S L raw)

namespace Sweep
variable (S) (L)

def diagEdges := (S.diagonals L).map fun i => L.arc (i,i)

theorem diagEdges_nd : (S.diagEdges L).Nodup :=
  List.pairwise_map.mpr ((S.diag_nodup L).imp (fun ne e =>
    ne (congrArg Prod.fst (L.arc_injective e))))

theorem diagEdges_cap (x : Fin (hostOrder b)) : edgeIncidence x (S.diagEdges L)≤1 := by
  suffices eq : edgeIncidence x (S.diagEdges L) =
      column ((S.diagonals L).flatMap (fun i => [L.left.toFun i,L.right.toFun i])) x from
    Nat.le_trans (Nat.le_of_eq eq) (S.diag_precharge L x)
  unfold edgeIncidence diagEdges column
  rw [←List.countP_eq_length_filter,List.countP_map,List.countP_flatMap]
  rw [List.countP_eq_length_filter,←DegreeLedger.count_eq_length_filter,DegreeLedger.count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold Function.comp
  have e (i : Fin b) : Graph.incident x (L.arc (i,i)) =
      ((L.left.toFun i==x) || (L.right.toFun i==x)) := by
    unfold SideLayout.arc Edge.ofDistinct Graph.incident
    split <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Edge.low,Edge.high,Bool.or_eq_true,beq_iff_eq] <;> grind
  rw [e]
  by_cases l : L.left.toFun i=x <;> by_cases r : L.right.toFun i=x
  · exact False.elim (L.separate i i (l.trans r.symm))
  all_goals simp [l,r]

end Sweep

namespace MatchedMenus

theorem jobs_bill (base : Nat) : (Work.plannedEdges (K.jobs base)).Perm (S.diagEdges L) := by
  have e := OddCatalogue.ofFn_flatMap_perm (fun i => (K.menus i).menu.heldEdges)
    (fun i => [L.arc (matchIndex S L i,matchIndex S L i)]) K.held
  have a : Work.plannedEdges (K.jobs base)=(List.ofFn (fun i => (K.menus i).menu.heldEdges)).flatten := by
    simp [jobs,Named.residualWorks,Work.plannedEdges,List.flatMap_def,
      List.map_ofFn,Function.comp_def,List.finRange,Named.residualWork]
  have b : (List.ofFn (fun i => [L.arc (matchIndex S L i,matchIndex S L i)])).flatten=S.diagEdges L := by
    unfold Sweep.diagEdges
    have eq : List.ofFn (fun i : MatchIndex S L => matchIndex S L i)=S.diagonals L :=
      List.ofFn_getElem
    have r := congrArg (List.map (fun i => L.arc (i,i))) eq
    simp only [List.map_ofFn,Function.comp_def] at r
    rw [←r]
    rw [←List.flatMap_singleton' (List.ofFn (fun x => L.arc (matchIndex S L x,matchIndex S L x))),
      List.flatMap_def,List.map_ofFn]
    rfl
  rw [a,←b]
  exact e

theorem jobs_cover (base : Nat) :
    ∀ i,L.arc (i,i)∈S.remainder.edges→L.arc (i,i)∈Work.plannedEdges (K.jobs base) := by
  intro i h
  exact (K.jobs_bill base).symm.subset (List.mem_map.mpr ⟨i,(S.diag_mem L i).mpr h,rfl⟩)

theorem binding_dom (base : Nat) (sep : ∀ J∈S.W,J.serial<base) :
    ∀ J∈S.liftWorks (K.jobs base),J∉S.W := by
  intro J h old
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have e := sep _ old
  change base+i.val<base at e
  omega

theorem binding_sep (d : CropAddress C) (base : Nat) :
    ∀ J∈S.W,∀ Q∈S.liftWorks (K.jobs base),S.labels.owner J≠(K.binding base d).owner Q := by
  intro J h Q hQ eq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hQ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  change S.labels.owner J=Named.offsetOwner K.menus base d
    (Work.lift S.remainder_sub
      ((K.menus i).residualWork S.remainder (K.stays_live i) (K.mask i) (base+i.val))) at eq
  rw [Named.offset_lookup] at eq
  exact K.unpaid i (List.mem_map.mpr ⟨J,h,eq⟩)

end MatchedMenus
end BHPT.PathCase.StageG
