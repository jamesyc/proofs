module
public import BHPT.SmallCoreKempeSwap

@[expose] public section
namespace BHPT.SmallCore.Coloring
open AtomPrep.PinMerge

def colorGraph (H : Graph w) (col : Edge w→Option (Fin k)) (a : Fin k) : Graph w :=
  ⟨H.edges.filter (fun e => decide (col e=some a)),H.nodup.filter _⟩

theorem one_color_degree {H : Graph w} {col : Edge w→Option (Fin k)}
    (ok : proper H col) (a : Fin k) (x : Fin w) : (colorGraph H col a).degree x≤1 := by
  let L := (colorGraph H col a).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  have nod := (colorGraph H col a).nodup.filter (fun e => decide (x=e.low ∨ x=e.high))
  change L.length≤1
  cases eq : L with
  | nil => simp
  | cons e r =>
    have all {u : Edge w} (hu : u∈L) :
        u∈H.edges ∧ endpoint u x ∧ col u=some a := by
      obtain ⟨p,ep⟩ := List.mem_filter.mp hu
      exact ⟨(List.mem_filter.mp p).1,(show endpoint _ _ from of_decide_eq_true (p:=_ = (Edge.low _) ∨ _ = (Edge.high _)) ep),
        of_decide_eq_true (List.mem_filter.mp p).2⟩
    have E := all (eq ▸ List.mem_cons_self)
    have zero : r=[] := List.eq_nil_iff_forall_not_mem.mpr (fun f fm => by
      have F := all (eq ▸ List.mem_cons_of_mem _ fm)
      have same := ok e E.1 f F.1 x E.2.1 F.2.1 a E.2.2 F.2.2
      exact (List.nodup_cons.mp (eq ▸ nod)).1 (same.symm ▸ fm))
    simp [zero]

theorem kempe_deg_bound {H : Graph w} {col : Edge w→Option (Fin k)}
    (ok : proper H col) (a b : Fin k) (x : Fin w) :
    (kempeGraph H col a b).degree x≤2 := by
  let A := (colorGraph H col a).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  let B := (colorGraph H col b).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  let L := (kempeGraph H col a b).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  have sub : L⊆A++B := by
    intro e em
    obtain ⟨c,ep⟩ := List.mem_filter.mp em
    obtain ⟨he,hc⟩ := List.mem_filter.mp c
    have opt : col e=some a ∨ col e=some b := of_decide_eq_true hc
    exact opt.elim (fun ca => List.mem_append_left _ (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨he,decide_eq_true ca⟩,ep⟩))
      (fun cb => List.mem_append_right _ (List.mem_filter.mpr
       ⟨List.mem_filter.mpr ⟨he,decide_eq_true cb⟩,ep⟩))
  have bound := (show L.Nodup from (kempeGraph H col a b).nodup.filter _).length_le_of_subset sub
  rw [List.length_append] at bound
  have a1 : A.length≤1 := one_color_degree ok a x
  have b1 : B.length≤1 := one_color_degree ok b x
  change L.length≤2
  omega

theorem kempe_deg_missing {H : Graph w} {col : Edge w→Option (Fin k)}
    (ok : proper H col) {a b : Fin k} {x : Fin w}
    (miss : missing H col x a ∨ missing H col x b) :
    (kempeGraph H col a b).degree x≤1 := by
  let A := (colorGraph H col a).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  let B := (colorGraph H col b).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  let L := (kempeGraph H col a b).edges.filter (fun e => decide (x=e.low ∨ x=e.high))
  have tests (e : Edge w) (em : e∈L) :
      e∈H.edges ∧ (col e=some a ∨ col e=some b) ∧ endpoint e x := by
    obtain ⟨c,ep⟩ := List.mem_filter.mp em
    obtain ⟨ he,hc ⟩ := List.mem_filter.mp c
    exact ⟨he,of_decide_eq_true hc,(show endpoint _ _ from of_decide_eq_true (p:=_ = (Edge.low _) ∨ _ = (Edge.high _)) ep)⟩
  change L.length≤1
  rcases miss with ma|mb
  · have sub : L⊆B := by
      intro e em
      obtain ⟨he,c,ex⟩ := tests e em
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨he,decide_eq_true (c.resolve_left (ma e he ex))⟩,decide_eq_true (show _ = (Edge.low _) ∨ _ = (Edge.high _) from ex)⟩
    exact Nat.le_trans ((show L.Nodup from (kempeGraph H col a b).nodup.filter _).length_le_of_subset sub)
      (one_color_degree ok b x)
  · have sub : L⊆A := by
      intro e em
      obtain ⟨he,c,ex⟩ := tests e em
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨he,decide_eq_true (c.resolve_right (mb e he ex))⟩,decide_eq_true (show _ = (Edge.low _) ∨ _ = (Edge.high _) from ex)⟩
    exact Nat.le_trans ((show L.Nodup from (kempeGraph H col a b).nodup.filter _).length_le_of_subset sub)
      (one_color_degree ok a x)

private theorem sum_degree_deficit (G : Graph w) (L : List (Fin w))
    (cap : ∀ x∈L,G.degree x≤2) :
    (L.map G.degree).sum+(L.map (fun x => 2-G.degree x)).sum=2*L.length := by
  induction L with
  | nil => rfl
  | cons x T ih =>
    have e := cap x List.mem_cons_self
    have tail := ih (fun y h => cap y (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem deficit_at_least (G : Graph w) (L : List (Fin w)) :
    (L.filter (fun x => decide (G.degree x≤1))).length ≤ (L.map (fun x => 2-G.degree x)).sum := by
  induction L with
  | nil => simp
  | cons x T ih =>
    by_cases h : G.degree x≤1 <;> simp [h] <;> omega

theorem component_ends_bound (H : Graph w) (r : Fin w) (cap : ∀ x,H.degree x≤2) :
    ((component H r).filter (fun x => decide (H.degree x≤1))).length≤2 := by
  let L := component H r
  let G := H.induce L
  have inner (x : Fin w) (hx : x∈L) : G.degree x=H.degree x :=
    H.induce_degree_eq_of_closed_neighborhood L hx (fun _ e => component_next hx e)
  have all : (L.map G.degree).sum=(L.map H.degree).sum :=
    congrArg List.sum ((List.map_congr_left (fun x h => inner x h)))
  have hs := G.degree_sum L (component_nd H r) (fun e h => ((H.mem_induce L e).mp h).2)
  rw [all] at hs
  have count := component_edge_lower H r
  change L.length≤G.edges.length+1 at count
  have lose := sum_degree_deficit H L (fun x _ => cap x)
  have low := deficit_at_least H L
  change (L.filter _).length≤2
  omega

/-- A Kempe component beginning at an alpha-missing vertex cannot contain
two other beta-missing vertices. This is the precise fan swap premise. -/
theorem two_missing_not_both {H : Graph w} {col : Edge w→Option (Fin k)}
    (ok : proper H col) {a b : Fin k} {r x y : Fin w}
    (rx : r≠x) (ry : r≠y) (xy : x≠y)
    (mr : missing H col r a) (mx : missing H col x b) (my : missing H col y b) :
    ¬(x∈component (kempeGraph H col a b) r ∧ y∈component (kempeGraph H col a b) r) := by
  intro hs
  let G := kempeGraph H col a b
  let L := (component G r).filter (fun u => decide (G.degree u≤1))
  have tests : [r,x,y]⊆L := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with eq|eq|eq <;> subst u
    · exact List.mem_filter.mpr ⟨mem_component.mpr (.same r),decide_eq_true (kempe_deg_missing ok (.inl mr))⟩
    · exact List.mem_filter.mpr ⟨hs.1,decide_eq_true (kempe_deg_missing ok (.inr mx))⟩
    · exact List.mem_filter.mpr ⟨hs.2,decide_eq_true (kempe_deg_missing ok (.inr my))⟩
  have nd : ([r,x,y] : List (Fin w)).Nodup := by simp [rx,ry,xy]
  have p := nd.length_le_of_subset tests
  have cap := component_ends_bound G r (kempe_deg_bound ok a b)
  change L.length≤2 at cap
  simp at p
  omega

end BHPT.SmallCore.Coloring
