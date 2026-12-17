module
public import BHPT.SmallCoreColorComponents
public import BHPT.SmallCorePartialColoring

@[expose] public section

namespace BHPT.SmallCore.Coloring
open AtomPrep.PinMerge

def twoColors (col : Edge w→Option (Fin k)) (a b : Fin k) (e : Edge w) : Bool :=
  decide (col e=some a ∨ col e=some b)

def kempeGraph (H : Graph w) (col : Edge w→Option (Fin k)) (a b : Fin k) : Graph w :=
  ⟨H.edges.filter (twoColors col a b),H.nodup.filter _⟩

def swapColor (a b : Fin k) (c : Option (Fin k)) : Option (Fin k) :=
  if c=some a then some b else if c=some b then some a else c

theorem swapColor_involutive (a b : Fin k) (c : Option (Fin k)) :
    swapColor a b (swapColor a b c)=c := by
  by_cases h : c=some a
  · subst c
    by_cases eq : a=b <;> simp [swapColor,eq,Ne.symm]
  · by_cases g : c=some b
    · subst c
      simp [swapColor,h]
    · simp [swapColor,h,g]

theorem swapColor_outside {a b : Fin k} {col : Option (Fin k)}
    (ha : col≠some a) (hb : col≠some b) : swapColor a b col=col :=
  by simp [swapColor,ha,hb]

noncomputable def kempeSwap (H : Graph w) (col : Edge w→Option (Fin k)) (a b : Fin k)
    (r : Fin w) (e : Edge w) : Option (Fin k) := by
  classical
  exact if e.low∈component (kempeGraph H col a b) r then swapColor a b (col e) else col e

theorem kempe_edge_same_component (H : Graph w) (col : Edge w→Option (Fin k)) (a b : Fin k)
    (r : Fin w) {e : Edge w} (em : e∈H.edges) (c : twoColors col a b e=true)
    {x : Fin w} (hx : endpoint e x) :
    e.low∈component (kempeGraph H col a b) r↔x∈component (kempeGraph H col a b) r := by
  rcases hx with eq|eq
  · subst x; rfl
  · subst x
    let G := kempeGraph H col a b
    have edge : G.Adj e.low e.high := ⟨e,List.mem_filter.mpr ⟨em,c⟩,.inl ⟨rfl,rfl⟩⟩
    exact ⟨fun h => component_next h edge,fun h => component_next h (G.adj_symm edge)⟩

theorem kempe_at_vertex (H : Graph w) (col : Edge w→Option (Fin k)) (a b : Fin k)
    (r : Fin w) {e : Edge w} (em : e∈H.edges) {x : Fin w} (hx : endpoint e x) :
    kempeSwap H col a b r e=
      (if x∈component (kempeGraph H col a b) r then swapColor a b (col e) else col e) := by
  classical
  by_cases h : twoColors col a b e=true
  · unfold kempeSwap
    have iff := kempe_edge_same_component H col a b r em h hx
    by_cases i : x∈component (kempeGraph H col a b) r
    · rw [ite_eq_left i,ite_eq_left (iff.mpr i)]
    · rw [ite_eq_right i,ite_eq_right (fun j => i (iff.mp j))]
  · have na : col e≠some a := fun ea => h (decide_eq_true (.inl ea))
    have nb : col e≠some b := fun eb => h (decide_eq_true (.inr eb))
    simp [kempeSwap,swapColor_outside na nb]

theorem kempe_proper {H : Graph w} {col : Edge w→Option (Fin k)} (ok : proper H col)
    (a b : Fin k) (r : Fin w) : proper H (kempeSwap H col a b r) := by
  classical
  intro e em f fm x ex fx c he hf
  rw [kempe_at_vertex H col a b r em ex] at he
  rw [kempe_at_vertex H col a b r fm fx] at hf
  by_cases hx : x∈component (kempeGraph H col a b) r
  · simp only [ite_eq_left hx] at he hf
    have ee := (congrArg (swapColor a b) he).symm
    have ff := (congrArg (swapColor a b) hf).symm
    rw [swapColor_involutive] at ee ff
    have factor : ∃ c', swapColor a b (some c)=some c' := by
      unfold swapColor
      split
      · exact ⟨b,rfl⟩
      · split
        · exact ⟨a,rfl⟩
        · exact ⟨c,rfl⟩
    obtain ⟨c',h⟩ := factor
    exact ok e em f fm x ex fx c' (ee.symm.trans h) (ff.symm.trans h)
  · simp only [ite_eq_right hx] at he hf
    exact ok e em f fm x ex fx c he hf

theorem kempe_away {H : Graph w} {col : Edge w→Option (Fin k)} {a b : Fin k}
    {r x : Fin w} {e : Edge w} (em : e∈H.edges) (ex : endpoint e x)
    (outside : x∉component (kempeGraph H col a b) r) :
    kempeSwap H col a b r e=col e := by
  classical
  rw [kempe_at_vertex H col a b r em ex,ite_eq_right outside]

theorem kempe_outside_colors {H : Graph w} {col : Edge w→Option (Fin k)} {a b : Fin k}
    {r : Fin w} {e : Edge w} (ha : col e≠some a) (hb : col e≠some b) :
    kempeSwap H col a b r e=col e := by
  classical
  simp [kempeSwap,swapColor_outside ha hb]

theorem kempe_missing_inside {H : Graph w} {col : Edge w→Option (Fin k)} {a b : Fin k}
    (ne : a≠b) {r x : Fin w} (inC : x∈component (kempeGraph H col a b) r) :
    (missing H (kempeSwap H col a b r) x a ↔ missing H col x b) ∧
      (missing H (kempeSwap H col a b r) x b ↔ missing H col x a) := by
  classical
  have atV (e : Edge w) (em : e∈H.edges) (ex : endpoint e x) :
      kempeSwap H col a b r e=swapColor a b (col e) := by
    rw [kempe_at_vertex H col a b r em ex,ite_eq_left inC]
  have first (c : Option (Fin k)) : swapColor a b c=some a ↔ c=some b := by
    constructor
    · intro h
      have n := congrArg (swapColor a b) h
      rw [swapColor_involutive] at n
      simpa [swapColor] using n
    · intro h
      simp [h,swapColor,ne.symm]
  have second (c : Option (Fin k)) : swapColor a b c=some b ↔ c=some a := by
    constructor
    · intro h
      have n := congrArg (swapColor a b) h
      rw [swapColor_involutive] at n
      simpa [swapColor,ne.symm] using n
    · intro h
      simp [h,swapColor]
  constructor
  · simp only [missing]
    exact ⟨fun h e em ep fact => h e em ep ((atV e em ep).trans ((first _).mpr fact)),
      fun h e em ep fact => h e em ep ((first _).mp ((atV e em ep).symm.trans fact))⟩
  · simp only [missing]
    exact ⟨fun h e em ep fact => h e em ep ((atV e em ep).trans ((second _).mpr fact)),
      fun h e em ep fact => h e em ep ((second _).mp ((atV e em ep).symm.trans fact))⟩

end BHPT.SmallCore.Coloring
