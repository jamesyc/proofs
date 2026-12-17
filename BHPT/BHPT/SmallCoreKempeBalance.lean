module
public import BHPT.SmallCoreKempeEnds

@[expose] public section

namespace BHPT.SmallCore.Coloring

private theorem filter_or_count {α : Type} (L : List α) (P Q : α→Bool)
    (apart : ∀ e∈L,P e=true→Q e≠true) :
    (L.filter (fun e => P e || Q e)).length=(L.filter P).length+(L.filter Q).length := by
  induction L with
  | nil => rfl
  | cons e A ih =>
    have h := ih (fun u um => apart u (List.mem_cons_of_mem _ um))
    cases hp : P e <;> cases hq : Q e <;>
      simp [hp,hq,h] <;> try omega
    exact False.elim (apart e List.mem_cons_self hp hq)

theorem kempe_degree_sum (H : Graph w) (col : Edge w→Option (Fin k))
    {a b : Fin k} (ne : a≠b) (L : List (Fin w)) (x : Fin w) :
    ((kempeGraph H col a b).induce L).degree x =
      ((colorGraph H col a).induce L).degree x+((colorGraph H col b).induce L).degree x := by
  unfold Graph.degree Graph.induce kempeGraph colorGraph
  simp only [List.filter_filter]
  let P (e : Edge w) := decide (x=e.low ∨ x=e.high) &&
    ((decide (e.low∈L ∧ e.high∈L)) && decide (col e=some a))
  let Q (e : Edge w) := decide (x=e.low ∨ x=e.high) &&
    ((decide (e.low∈L ∧ e.high∈L)) && decide (col e=some b))
  have apart (e : Edge w) (_ : e∈H.edges) (pe : P e=true) (qe : Q e=true) : False := by
    have pe' : col e=some a := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pe).2).2
    have qe' : col e=some b := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp qe).2).2
    exact ne (Option.some.inj (pe'.symm.trans qe'))
  have split := filter_or_count H.edges P Q apart
  have predicate (e : Edge w) :
      (decide (x=e.low ∨ x=e.high) &&
        ((decide (e.low∈L ∧ e.high∈L)) && twoColors col a b e))= (P e || Q e) := by
    apply Bool.eq_iff_iff.mpr
    simp only [P,Q,Bool.and_eq_true_iff,Bool.or_eq_true_iff,decide_eq_true_eq,twoColors]
    grind
  rw [List.filter_congr (fun e _ => predicate e)]
  exact split

theorem component_color_balance {H : Graph w} {col : Edge w→Option (Fin k)}
    (ok : proper H col) {a b : Fin k} (ne : a≠b) (r : Fin w) :
    let L := component (kempeGraph H col a b) r
    let A := ((colorGraph H col a).induce L).edges.length
    let B := ((colorGraph H col b).induce L).edges.length
    A≤B+1 ∧ B≤A+1 := by
  let G := kempeGraph H col a b
  let L := component G r
  let A := (colorGraph H col a).induce L
  let B := (colorGraph H col b).induce L
  let C := G.induce L
  have nd := component_nd G r
  have aCap (x : Fin w) : A.degree x≤1 :=
    Nat.le_trans (Graph.degree_induce_le _ _ _) (one_color_degree ok a x)
  have bCap (x : Fin w) : B.degree x≤1 :=
    Nat.le_trans (Graph.degree_induce_le _ _ _) (one_color_degree ok b x)
  have cCap (x : Fin w) : C.degree x≤2 :=
    Nat.le_trans (Graph.degree_induce_le _ _ _) (kempe_deg_bound ok a b x)
  have aSum := A.degree_sum L nd (fun e h => ((Graph.mem_induce _ _ e).mp h).2)
  have bSum := B.degree_sum L nd (fun e h => ((Graph.mem_induce _ _ e).mp h).2)
  have cSum := C.degree_sum L nd (fun e h => ((Graph.mem_induce _ _ e).mp h).2)
  have addDeg (x : Fin w) : C.degree x=A.degree x+B.degree x := kempe_degree_sum H col ne L x
  have addSum : (L.map C.degree).sum=(L.map A.degree).sum+(L.map B.degree).sum := by
    rw [List.map_congr_left (fun x _ => addDeg x)]
    induction L with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons] at *
      omega
  have aCount : (L.map A.degree).sum≤L.length := by
    have obs := DegreeLedger.sum_map_le L A.degree (fun _ => 1) (fun x _ => aCap x)
    have one : (L.map (fun _ => (1:Nat))).sum=L.length := by
      simpa [mass] using (mass_const L 1)
    rwa [one] at obs
  have bCount : (L.map B.degree).sum≤L.length := by
    have obs := DegreeLedger.sum_map_le L B.degree (fun _ => 1) (fun x _ => bCap x)
    have one : (L.map (fun _ => (1:Nat))).sum=L.length := by
      simpa [mass] using (mass_const L 1)
    rwa [one] at obs
  have conn := component_edge_lower G r
  change L.length≤C.edges.length+1 at conn
  change A.edges.length≤B.edges.length+1 ∧ B.edges.length≤A.edges.length+1
  omega

end BHPT.SmallCore.Coloring
