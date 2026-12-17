module
public import BHPT.PathCOddPassing

@[expose] public section

/-! The off-special fixed-edge demand is at most one because the entire
precharge is the list of genuine Hall odd-star edges. -/
namespace BHPT.PathCase.OddRow.OddReceipt
open BHPT.SmallCore
variable {v g : Nat} {J : OddRow g} {H : Graph v} {o : Fin v} {W : Fin g→Fin v→Bool}
  (P : J.OddReceipt H o W)

theorem edge_injective {a c : J.Role} (eq : P.edge a=P.edge c) : a=c :=
  P.head_used (congrArg (OddRow.other o) eq)

theorem heads_distinct : (J.roles.map P.head).Nodup :=
  List.pairwise_map.mpr (J.roles_nd.imp (fun ne e => ne (P.head_used e)))

include P in
theorem head_incidence (x : Fin v) (away : x≠o) :
    edgeIncidence x (OddRow.oddEdges H o) ≤ 1 := by
  have p := edgeIncidence_perm x P.advertised_edges
  rw [←p]
  unfold edgeIncidence
  rw [←List.countP_eq_length_filter,List.countP_map]
  have f (a : J.Role) : Graph.incident x (P.edge a)=(P.head a==x) := by
    have m := P.physical a
    rcases OddRow.other_incidence m with ⟨l,r⟩|⟨l,r⟩
    · change decide (x=(P.edge a).low ∨ x=(P.edge a).high)=((OddRow.other o (P.edge a))==x)
      rw [←l,←r]
      by_cases h : x=OddRow.other o (P.edge a)
      · simp [h]
      · simp [away,h,Ne.symm h]
    · change decide (x=(P.edge a).low ∨ x=(P.edge a).high)=((OddRow.other o (P.edge a))==x)
      rw [←l,←r]
      by_cases h : x=OddRow.other o (P.edge a)
      · simp [h]
      · simp [away,h,Ne.symm h]
  have F := funext f
  change J.roles.countP (fun a => Graph.incident x (P.edge a))≤1
  rw [F]
  simpa only [column,List.countP_map,Function.comp_def] using DHall.column_one (P.heads_distinct) x

end BHPT.PathCase.OddRow.OddReceipt
