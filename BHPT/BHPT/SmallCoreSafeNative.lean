module
public import BHPT.SmallCoreSafeRowCount

@[expose] public section

/-! Native simple-graph handoff: the safe row consists of distinct
actual neighboring blocks and uses only original, allowed pairs. -/
namespace BHPT.SmallCore.SafePairs

variable {l : Nat}

def nativeShares (G : Graph l) (w : Fin G.edges.length→Rat)
    (lo : ∀ e,0≤w e) (hi : ∀ e,w e≤1) : Shares l G.edges.length :=
  ⟨graphPairs G,w,lo,hi⟩

def other (A : Pairs l p) : Fin (p+p)→Fin l := Fin.addCases A.hi A.lo

def incidentEdge (G : Graph l) (a : Fin (G.edges.length+G.edges.length)) : Edge l :=
  G.edges.get ((graphPairs G).incidence.left a)

theorem incidence_endpoints (G : Graph l) (a : Fin (G.edges.length+G.edges.length)) :
    let x := (graphPairs G).incidence.right a
    let y := other (graphPairs G) a
    let g := incidentEdge G a
    (x=g.low ∧ y=g.high) ∨ (x=g.high ∧ y=g.low) := by
  dsimp only
  refine Fin.addCases ?_ ?_ a
  · intro e
    simp only [graphPairs,Pairs.incidence,Fin.addCases_left,id_eq,other,incidentEdge]
    exact .inl ⟨trivial,trivial⟩
  · intro e
    simp only [graphPairs,Pairs.incidence,Fin.addCases_right,id_eq,other,incidentEdge]
    exact .inr ⟨trivial,trivial⟩

theorem native_incident_inj (G : Graph l)
    {a b : Fin (G.edges.length+G.edges.length)}
    (atSame : (graphPairs G).incidence.right a=(graphPairs G).incidence.right b)
    (eq : incidentEdge G a=incidentEdge G b) : a=b := by
  revert atSame eq
  refine Fin.addCases ?_ ?_ a
  · intro e
    refine Fin.addCases ?_ ?_ b
    · intro f atSame eq
      have a : e=f := Fin.ext (G.nodup.getElem_inj.mp (by
        simpa only [incidentEdge,Pairs.incidence,Fin.addCases_left,id_eq,List.get_eq_getElem] using eq))
      exact congrArg (Fin.castAdd _) a
    · intro f atSame eq
      simp only [Pairs.incidence,Fin.addCases_left,Fin.addCases_right,graphPairs] at atSame
      simp only [incidentEdge,Pairs.incidence,Fin.addCases_left,Fin.addCases_right,id_eq] at eq
      change (G.edges.get e).low=(G.edges.get f).high at atSame
      rw [eq] at atSame
      exact False.elim ((G.edges.get f).low_ne_high atSame)
  · intro e
    refine Fin.addCases ?_ ?_ b
    · intro f atSame eq
      simp only [Pairs.incidence,Fin.addCases_left,Fin.addCases_right,graphPairs] at atSame
      simp only [incidentEdge,Pairs.incidence,Fin.addCases_left,Fin.addCases_right,id_eq] at eq
      change (G.edges.get e).high=(G.edges.get f).low at atSame
      rw [eq] at atSame
      exact False.elim ((G.edges.get f).low_ne_high atSame.symm)
    · intro f atSame eq
      have a : e=f := Fin.ext (G.nodup.getElem_inj.mp (by
        simpa only [incidentEdge,Pairs.incidence,Fin.addCases_right,id_eq,List.get_eq_getElem] using eq))
      exact congrArg (Fin.natAdd _) a

theorem equality_of_endpoints {g h : Edge l} {x y : Fin l}
    (a : (x=g.low ∧ y=g.high) ∨ (x=g.high ∧ y=g.low))
    (b : (x=h.low ∧ y=h.high) ∨ (x=h.high ∧ y=h.low)) : g=h := by
  rcases a with ⟨a₁,a₂⟩ | ⟨a₁,a₂⟩ <;> rcases b with ⟨b₁,b₂⟩ | ⟨b₁,b₂⟩
  · exact Subtype.ext (Prod.ext (a₁.symm.trans b₁) (a₂.symm.trans b₂))
  · have g' : g.low.val<g.high.val := g.property
    have h' : h.low.val<h.high.val := h.property
    rw [←a₁,←a₂] at g'
    rw [←b₁,←b₂] at h'
    omega
  · have g' : g.low.val<g.high.val := g.property
    have h' : h.low.val<h.high.val := h.property
    rw [←a₁,←a₂] at g'
    rw [←b₁,←b₂] at h'
    omega
  · exact Subtype.ext (Prod.ext (a₂.symm.trans b₂) (a₁.symm.trans b₁))

theorem native_neighbor_inj (G : Graph l)
    {a b : Fin (G.edges.length+G.edges.length)}
    (atSame : (graphPairs G).incidence.right a=(graphPairs G).incidence.right b)
    (sameOther : other (graphPairs G) a=other (graphPairs G) b) : a=b := by
  apply native_incident_inj G atSame
  have A := incidence_endpoints G a
  have B := incidence_endpoints G b
  dsimp only at A B
  rw [atSame,sameOther] at A
  exact equality_of_endpoints A B

namespace Native

variable (G : Graph l) {w : Fin G.edges.length→Rat}
  {lo : ∀ e,0≤w e} {hi : ∀ e,w e≤1}

theorem row_degree (x : Fin l) : ((nativeShares G w lo hi).row x).length=G.degree x := by
  let S := nativeShares G w lo hi
  let L := S.row x
  have rn : L.Nodup := (List.nodup_finRange _).filter _
  have mn : (L.map (incidentEdge G)).Nodup := by
    apply List.pairwise_map.mpr
    apply rn.imp_of_mem
    intro a b ha hb ne eq
    have ma := (mem_bucket ..).mp ha
    have mb := (mem_bucket ..).mp hb
    exact ne (native_incident_inj G (ma.2.trans mb.2.symm) eq)
  let R := G.edges.filter fun e => decide (x=e.low ∨ x=e.high)
  have nd : R.Nodup := G.nodup.filter _
  have equals : (L.map (incidentEdge G)).Perm R := by
    apply (List.perm_ext_iff_of_nodup mn nd).mpr
    intro e
    change _ ↔ e∈G.edges.filter _
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      have mx := ((mem_bucket ..).mp ha).2
      have ep := incidence_endpoints G a
      dsimp only at ep
      change (graphPairs G).incidence.right a=x at mx
      rw [mx] at ep
      exact ⟨List.mem_iff_get.mpr ⟨(graphPairs G).incidence.left a,rfl⟩,ep.elim (fun h => .inl h.1) (fun h => .inr h.1)⟩
    · rintro ⟨mem,h | h⟩
      all_goals obtain ⟨e',defeq⟩ := List.mem_iff_get.mp mem
      · refine List.mem_map.mpr ⟨Pairs.lowerInc e',?_,?_⟩
        · apply (mem_bucket ..).mpr
          exact ⟨List.mem_finRange _, by
            change (graphPairs G).incidence.right (Pairs.lowerInc e')=x
            simpa only [graphPairs,Pairs.incidence,Pairs.lowerInc,Fin.addCases_left,defeq] using h.symm⟩
        · simpa only [incidentEdge,Pairs.incidence,Pairs.lowerInc,Fin.addCases_left,id_eq] using defeq
      · refine List.mem_map.mpr ⟨Pairs.upperInc e',?_,?_⟩
        · apply (mem_bucket ..).mpr
          exact ⟨List.mem_finRange _, by
            change (graphPairs G).incidence.right (Pairs.upperInc e')=x
            simpa only [graphPairs,Pairs.incidence,Pairs.upperInc,Fin.addCases_right,defeq] using h.symm⟩
        · simpa only [incidentEdge,Pairs.incidence,Pairs.upperInc,Fin.addCases_right,id_eq] using defeq
  change L.length=R.length
  simpa only [List.length_map] using equals.length_eq

def neighbors (C : (nativeShares G w lo hi).Choice) (x : Fin l) : List (Fin l) :=
  (C.safeRow x).map (other (graphPairs G))

theorem unique_neighbors (C : (nativeShares G w lo hi).Choice) (x : Fin l) :
    (neighbors G C x).Nodup := by
  have nd : (C.safeRow x).Nodup := ((List.nodup_finRange _).filter _).filter _
  apply List.pairwise_map.mpr
  apply nd.imp_of_mem
  intro a b ha hb ne eq
  have a' := ((mem_bucket ..).mp (List.mem_filter.mp ha).1).2
  have b' := ((mem_bucket ..).mp (List.mem_filter.mp hb).1).2
  exact ne (native_neighbor_inj G (a'.trans b'.symm) eq)

theorem neighbors_legal (C : (nativeShares G w lo hi).Choice) (x y : Fin l)
    (mem : y∈neighbors G C x) :
    G.Adj x y ∧ ∃ e : Fin G.edges.length, C.safe e ∧
      ((G.edges.get e).low=x ∧ (G.edges.get e).high=y ∨
        (G.edges.get e).high=x ∧ (G.edges.get e).low=y) := by
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp mem
  let id := (graphPairs G).incidence.left a
  have row := (List.mem_filter.mp am).1
  have xeq : (graphPairs G).incidence.right a=x := ((mem_bucket ..).mp row).2
  have want := incidence_endpoints G a
  dsimp only at want
  rw [xeq] at want
  have safe : C.safe id := of_decide_eq_true (List.mem_filter.mp am).2
  have hm : incidentEdge G a∈G.edges := List.mem_iff_get.mpr ⟨id,rfl⟩
  refine ⟨⟨incidentEdge G a,hm,want⟩,id,safe,?_⟩
  rcases want with h | h
  · exact .inl ⟨h.1.symm,h.2.symm⟩
  · exact .inr ⟨h.1.symm,h.2.symm⟩

theorem native_row_upper {w : Fin G.edges.length→Rat}
    {lo : ∀ e,0≤w e} {hi : ∀ e,w e≤1} (x : Fin l) : G.degree x≤l := by
  let S := nativeShares G w lo hi
  let L := S.row x
  let R := L.map (other (graphPairs G))
  have nd : L.Nodup := (List.nodup_finRange _).filter _
  have yes : R.Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro a b ha hb ne eq
    have a' := ((mem_bucket ..).mp ha).2
    have b' := ((mem_bucket ..).mp hb).2
    exact ne (native_neighbor_inj G (a'.trans b'.symm) eq)
  have n := yes.length_le_of_subset (l₂ := List.finRange l) (fun {_} _ => List.mem_finRange _)
  change (L.map (other (graphPairs G))).length≤(List.finRange l).length at n
  rw [List.length_map,List.length_finRange] at n
  have h : L.length=G.degree x := row_degree G (w:=w) (lo:=lo) (hi:=hi) x
  exact h ▸ n

theorem native_safe_degree (C : (nativeShares G w lo hi).Choice)
    (order : 100000≤l) (near : ∀ x,l≤G.degree x+3) (x : Fin l) :
    53*l≤100*(neighbors G C x).length := by
  unfold neighbors
  rw [List.length_map]
  exact C.safe_block_density x order (by rw [row_degree G]; exact near x)

end Native
end BHPT.SmallCore.SafePairs
