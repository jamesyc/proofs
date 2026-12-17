module
public import BHPT.SmallCoreHigh

@[expose] public section

/-! Shared partial simple-edge coloring interface for Vizing fan and
Kempe components. Unpaid edges are explicit None, not a dummy color. -/
namespace BHPT.SmallCore.Coloring

def proper (H : Graph w) (col : Edge w → Option (Fin k)) : Prop :=
  ∀ e∈H.edges, ∀ f∈H.edges, ∀ x, endpoint e x → endpoint f x →
    ∀ c, col e=some c → col f=some c → e=f

def missing (H : Graph w) (col : Edge w → Option (Fin k)) (x : Fin w) (c : Fin k) : Prop :=
  ∀ e∈H.edges, endpoint e x → col e≠some c

theorem has_missing (H : Graph w) (col : Edge w→Option (Fin k)) (x : Fin w)
    (degree : H.degree x<k) : ∃ c,missing H col x c := by
  classical
  apply Classical.byContradiction
  intro no
  simp [missing] at no
  let L := (List.finRange k).map some
  let R := (H.edges.filter (Graph.incident x)).map col
  have nd : L.Nodup := List.Pairwise.map some (fun _ _ ne eq => ne (Option.some.inj eq)) (List.nodup_finRange k)
  have sub : L⊆R := by
    intro t ht
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,b,ab,he,hx,hc⟩ := no c
    let e : Edge w := ⟨(a,b),ab⟩
    apply List.mem_map.mpr
    exact ⟨e,List.mem_filter.mpr ⟨he,by simpa [Graph.incident,endpoint] using hx⟩,hc⟩
  have len := nd.length_le_of_subset sub
  simp only [L,R,List.length_map,List.length_finRange] at len
  change k≤H.degree x at len
  omega

def tip (x : Fin w) (e : Edge w) : Fin w :=
  if e.low=x then e.high else e.low

theorem tip_end {x : Fin w} {e : Edge w} (hit : endpoint e x) :
    endpoint e (tip x e) ∧ tip x e≠x := by
  unfold tip
  rcases hit with h | h
  · rw [ite_eq_left h.symm]
    exact ⟨.inr rfl,fun same => e.low_ne_high (h.symm.trans same.symm)⟩
  · have ne : e.low≠x := fun same => e.low_ne_high (same.trans h)
    rw [ite_eq_right ne]
    exact ⟨.inl rfl,ne⟩

theorem all_ends {x y : Fin w} {e : Edge w} (hit : endpoint e x) (hy : endpoint e y) :
    y=x ∨ y=tip x e := by
  unfold tip
  rcases hit with h | h
  · rw [ite_eq_left h.symm]
    exact hy.imp (fun z => z.trans h.symm) id
  · have ne : e.low≠x := fun same => e.low_ne_high (same.trans h)
    rw [ite_eq_right ne]
    exact (hy.imp id (fun z => z.trans h.symm)).symm

theorem tip_inj {x : Fin w} {e f : Edge w} (hit : endpoint e x) (hft : endpoint f x)
    (same : tip x e=tip x f) : e=f := by
  have h₁ := (tip_end hit).1
  have h₂ : endpoint f (tip x e) := same.symm ▸ (tip_end hft).1
  rcases hit with a | a <;> rcases hft with b | b
  all_goals
    rcases h₁ with c | c <;> rcases h₂ with d | d
    all_goals
      first
      | exact False.elim ((tip_end (show endpoint e x from Or.inl a)).2 (c.trans a.symm))
      | exact False.elim ((tip_end (show endpoint e x from Or.inr a)).2 (c.trans a.symm))
      | exact False.elim ((tip_end (show endpoint e x from Or.inl a)).2 (d.trans b.symm))
      | exact False.elim ((tip_end (show endpoint e x from Or.inr a)).2 (d.trans b.symm))
      | exact Subtype.ext (Prod.ext (a.symm.trans b) (c.symm.trans d))
      | exact Subtype.ext (Prod.ext (c.symm.trans d) (a.symm.trans b))
      | have hi := e.property
        have hj := f.property
        change e.low.val<e.high.val at hi
        change f.low.val<f.high.val at hj
        have l := congrArg Fin.val (a.symm.trans b)
        have m := congrArg Fin.val (c.symm.trans d)
        omega

end BHPT.SmallCore.Coloring
