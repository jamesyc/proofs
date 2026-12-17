module
public import BHPT.PathChestBridgeBoard

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

/-- One perfect matching of actual physical labels. -/
structure Weave (M : Fin b → Fin b → Bool) (L K : List (Fin b))
    (R : Stock (Fin b)) : Prop where
  left : (R.map Prod.fst).Perm L
  right : (R.map Prod.snd).Perm K
  valid : ∀ e ∈ R, M e.1 e.2 = true

/-- Disjoint menus: a physical pair is never offered twice. -/
structure Options (M : Fin b → Fin b → Bool) (L K : List (Fin b)) (d : Nat) where
  rows : List (Stock (Fin b))
  width : rows.length = d
  legal : ∀ R ∈ rows, Weave M L K R
  spread : rows.flatten.Nodup

theorem Tablet.options (B : Tablet M L K n) (h : roomFor M L K a) :
    Nonempty (Options M L K a) := by
  obtain ⟨P,sz,nd,control⟩ := matching_layers B.graph a (B.room h)
  refine ⟨⟨P.map (List.map B.entry),by simp [sz],?_,?_⟩⟩
  · intro R hR
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hR
    obtain ⟨l,r⟩ := control C hC
    refine ⟨?_,?_,?_⟩
    · rw [List.map_map,show Prod.fst ∘ B.entry = B.row ∘ B.graph.left from rfl,
        ←List.map_map]
      exact (l.map B.row).trans (by rw [B.rows])
    · rw [List.map_map,show Prod.snd ∘ B.entry = B.col ∘ B.graph.right from rfl,
        ←List.map_map]
      exact (r.map B.col).trans (by rw [B.cols])
    · intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact B.legal i
  · rw [←List.map_flatten]
    exact nodup_key nd (fun _ _ _ _ h => B.unique h)

theorem alternatives (h : Floor p w r k) (q : Stats M L K p w r)
    (keep : Fin b → Fin b → Bool)
    (rows : limitedRows keep L K (2*(300*unit w k)))
    (cols : limitedCols keep L K (2*(300*unit w k))) :
    Nonempty (Options (survives M keep) L K (2000 * unit w k)) := by
  obtain ⟨f,hf⟩ := enumerate_at K q.square.symm
  let A : Tablet (survives M keep) L K L.length :=
    ⟨L.get,f,complete_index _,hf,q.rows,q.cols⟩
  exact A.options (survive_room (h.room q) q.rows q.cols q.square rows cols)

open Vacancy Round
variable {v : Vacancy.Data b} {Z : List (Fin b)} {D : List (Round.Trio b)}
  {ε g d : Rat} {Y : ArcStock b} {x : Site b}

/-- At each outer site, after any earlier legal choices satisfying
the two endpoint budgets, there remain linearly many edge-disjoint
perfect matchings on the actual inner arcs. -/
theorem Cleared.options (c : Cleared v D ε Y) (s : Round.Split v)
    (a : Round.Sweep v Z ε g D)
    (reg : Regular v.E (domain v) v.I v.p d)
    (core : onCore (sites (domain v)) v.E)
    (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g) (hx : x ∈ sites v.O)
    (h : Floor v.p (width v) (debitSize v ε g d) k)
    (keep : Fin b → Fin b → Bool)
    (rows : limitedRows keep (wing Y v.I x true) (wing Y v.I x false)
      (2*(300*unit (width v) k)))
    (cols : limitedCols keep (wing Y v.I x true) (wing Y v.I x false)
      (2*(300*unit (width v) k))) :
    Nonempty (Options (survives (across v.E x) keep)
      (wing Y v.I x true) (wing Y v.I x false) (2000 * unit (width v) k)) :=
  alternatives h (c.stats s a reg core rate g0 hx) keep rows cols

end BHPT.PathCase.Engine.Clear
