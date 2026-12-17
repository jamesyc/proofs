module
public import BHPT.SmallCoreRegularRemoval
public import BHPT.SmallCorePrimary

@[expose] public section

/-! Orient only the actual excluded-bin clique. Its capacities are
calculated from all original active bin loads, before bin removal. -/
namespace BHPT.SmallCore

theorem induced_complete_degree (U : List (Fin b)) (nd : U.Nodup) {x : Fin b}
    (hx : x∈U) : ((Edge.graphComplete b).induce U).degree x=U.length-1 := by
  let G := (Edge.graphComplete b).induce U
  let E := G.edges.filter (Graph.incident x)
  have endAt (e : Edge b) (em : e∈E) : endpoint e x :=
    by simpa [Graph.incident,endpoint] using (List.mem_filter.mp em).2
  have inj (e f : Edge b) (em : e∈E) (fm : f∈E) (eq : other x e=other x f) : e=f := by
    calc
      e = Edge.ofDistinct x (other x e) (other_ne x e (endAt e em)) :=
        (other_recovers x e (endAt e em)).symm
      _ = Edge.ofDistinct x (other x f) (other_ne x f (endAt f fm)) := by congr 1
      _ = f := other_recovers x f (endAt f fm)
  have endIn {e : Edge b} (em : e∈G.edges) {y : Fin b} (ep : endpoint e y) : y∈U := by
    have q := (Graph.mem_induce _ _ _).mp em
    rcases ep with rfl|rfl
    · exact q.2.1
    · exact q.2.2
  have mapND : (E.map (other x)).Nodup :=
    List.pairwise_map.mpr ((G.nodup.filter _).imp_of_mem
      (fun em fm ne eq => ne (inj _ _ em fm eq)))
  have perm : (E.map (other x)).Perm (Hall.without U [x]) := by
    apply (List.perm_ext_iff_of_nodup mapND (Hall.without_nodup nd)).mpr
    intro y
    constructor
    · intro hit
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp hit
      exact Hall.mem_without.mpr ⟨endIn (List.mem_filter.mp em).1 (other_is_endpoint x e),
        by simpa only [List.mem_singleton] using (other_ne x e (endAt e em)).symm⟩
    · intro hit
      obtain ⟨yu,yx⟩ := Hall.mem_without.mp hit
      have ne : x≠y := fun h => yx (List.mem_singleton.mpr h.symm)
      let e := Edge.ofDistinct x y ne
      have xend := ofDistinct_incident ne
      have yend : endpoint e y := by rw [←other_ofDistinct ne]; exact other_is_endpoint x e
      have both : e.low∈U ∧ e.high∈U := by
        rcases xend with h|h
        · have hy : y=e.high := (yend.resolve_left (fun eq => ne.symm (eq.trans h.symm)))
          exact ⟨h ▸ hx,hy ▸ yu⟩
        · have hy : y=e.low := (yend.resolve_right (fun eq => ne.symm (eq.trans h.symm)))
          exact ⟨hy ▸ yu,h ▸ hx⟩
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr
        ⟨(Graph.mem_induce _ _ _).mpr ⟨Edge.mem_complete _,both⟩,decide_eq_true xend⟩,
        other_ofDistinct ne⟩
  have len := perm.length_eq
  rw [List.length_map] at len
  have q := Hall.length_without nd (show [x].Nodup by simp)
    (fun y m => (List.mem_singleton.mp m).symm ▸ hx)
  change E.length=U.length-1
  simp only [List.length_singleton] at q
  omega

namespace HeadQuota
variable {E : List (Edge b)} {cap : Fin b→Nat}

def outgoingHeads (Q : HeadQuota E cap) (x : Fin b) : List (Fin b) :=
  (Q.outgoing x).map (fun e => (Q.slot e).1)

theorem outgoing_head_names (Q : HeadQuota E cap)
    {x : Fin b} {e : {e // e∈E}} (em : e∈Q.outgoing x) :
    (Q.slot e).1=other x e.val ∧ (Q.slot e).1≠x := by
  have tail := Q.outgoing_mem.mp em
  have ne : (Q.slot e).1≠x := by rw [←tail];exact other_ne _ _ (Q.endpoint e)
  have o := ((endpoint_left_or_other (Q.tail_incident e)).mp (Q.endpoint e)).resolve_left
       (by simpa only [tail] using ne)
  rw [tail] at o
  exact ⟨o,ne⟩

theorem outgoing_heads_nodup (Q : HeadQuota E cap) (nd : E.Nodup) (x : Fin b) :
    (Q.outgoingHeads x).Nodup := by
  apply List.pairwise_map.mpr
  apply (Q.outgoing_nodup nd x).imp_of_mem
  intro e f em fm ne eq
  obtain ⟨eh,_⟩ := Q.outgoing_head_names em
  obtain ⟨fh,_⟩ := Q.outgoing_head_names fm
  have ident : other x e.val=other x f.val := eh.symm.trans (eq.trans fh)
  have ev : SmallCore.endpoint e.val x := Q.outgoing_mem.mp em ▸ Q.tail_incident e
  have fv : SmallCore.endpoint f.val x := Q.outgoing_mem.mp fm ▸ Q.tail_incident f
  apply ne
  apply Subtype.ext
  calc
    e.val = Edge.ofDistinct x (other x e.val) (other_ne x e.val ev) := (other_recovers x e.val ev).symm
    _ = Edge.ofDistinct x (other x f.val) (other_ne x f.val fv) := by congr 1
    _ = f.val := other_recovers x f.val fv

end HeadQuota

namespace Regular
variable {F : Family g} {n m r p d : Nat} {δ β : Rat} (D : List (Fin g))

abbrev binQuota (n : Nat) (F : Family g) (m : Nat) (D : List (Fin g)) :=
  HeadQuota ((Edge.graphComplete (m+1)).induce (excluded F m D)).edges
    (fun x => 2*n-load F m x)

theorem orient_excluded (input : SortedInput F n m) (room : Room n m r δ β p d)
    (global : totalEdges F≤n*(2*n+1)) :
    Nonempty (binQuota n F m D) := by
  apply orient_original_bins n (load F m) (excluded F m D)
    ((List.nodup_finRange _).filter _) (fun x => (input.band x).2)
    (allocate_span (sizes F) input.bounded)
  have mass_eq : mass (List.finRange (m+1)) (load F m)=totalEdges F := by
    change _=Series (sizes F)
    rw [←sum_binLoad (sizes F) (slot F m)]
    simp only [mass,Series,List.finRange,List.map_ofFn,Function.comp_def]
  rw [mass_eq]
  have total := room.total
  by_cases zero : p=0
  · have e : m+1=2*n+1 := by omega
    exact Or.inl ⟨e,by simpa only [e] using global⟩
  · have upper := Nat.le_of_lt input.upper
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (m+1) n] at upper
    exact Or.inr ⟨by omega,by omega,upper⟩

theorem bin_outgoing_count (Q : binQuota n F m D) {x : Fin (m+1)}
    (xU : x∈excluded F m D) :
    Q.indegree x+(Q.outgoingHeads x).length=(excluded F m D).length-1 := by
  have eq := Q.incident_balance x
  change Q.indegree x+(Q.outgoing x).length=((Edge.graphComplete (m+1)).induce (excluded F m D)).degree x at eq
  rw [induced_complete_degree (excluded F m D) ((List.nodup_finRange _).filter _) xU] at eq
  simpa only [HeadQuota.outgoingHeads,List.length_map] using eq

theorem bin_outgoing_inside (Q : binQuota n F m D) {x y : Fin (m+1)}
    (h : y∈Q.outgoingHeads x) : y∈excluded F m D ∧ y≠x := by
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp h
  have ends := (Graph.mem_induce _ _ _).mp e.property
  refine ⟨?_,(Q.outgoing_head_names em).2⟩
  rcases Q.endpoint e with eq|eq
  · exact eq.symm ▸ ends.2.1
  · exact eq.symm ▸ ends.2.2

end Regular
end BHPT.SmallCore
