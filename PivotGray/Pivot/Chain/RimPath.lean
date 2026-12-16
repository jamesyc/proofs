module
public import Pivot.Chain.RimRed
public import Pivot.Chain.RimBlue

/-!
# Two-layer traversal on the compressed labels

At the marked centre edge we can insert all the unchanged crossings
from the first vertex, by going out along the full interior path in
one layer and coming back in the other.
-/
@[expose] public section
namespace Pivot.Rim

variable {α : Type} {R : α → α → Prop} {B : α → List Nat}
  {l r : α} {d : Nat} {S T : α → Prop}

/-- The palette of abstract vertices over the rows. -/
def Palette (S T : α → Prop) (r : α) (B : α → List Nat) (D J : Bool)
    (v : V α) : Prop :=
  S v.1 ∧ match v.2.1 with
    | .center => True
    | .step => v.1 = r
    | .move => v.2.2 = false ∨ ¬ T v.1
    | .fixed => J = true
    | .delta => D = true ∧ v.2.2 = true ∧ T v.1
    | .back i => i ∈ B v.1

def SplitRows (S T : α → Prop) (R : α → α → Prop) (l r : α) : Prop :=
  (∀ x, S x → T x) ∨
    ∃ v w u, Hamilton (fun z => S z ∧ T z) R l v ∧ R v w ∧
      (S w ∧ ¬ T w) ∧ Hamilton (fun z => S z ∧ ¬ T z) R r u

theorem palette_iff (hr : S r) (D J : Bool) (v : V α) :
    Palette S T r B D J v ↔
      (Area (fun z => S z ∧ T z) (Red B D) v ∨
      Area (fun z => S z ∧ ¬ T z) (Blue B) v ∨ Done r v) ∨ J ∧ Keep S v := by
  rcases v with ⟨z,g,b⟩
  cases g <;> cases b <;>
    simp [Palette,Area,Red,Core,Blue,Back,Done,Keep] <;> grind

theorem paletteMark (s : ∀ {i j}, R i j → R j i) (D : Bool)
    (hd : d ∈ B l) (h : Hamilton S R l r) (hr : l ≠ r → B r = [])
    (split : SplitRows S T R l r) :
    ∃ z b, (z = l ∨ z = r) ∧
      Marked (Palette S T r B D false) (Next R) (W l d false) (B1 r)
        (z,.center,b) (z,.center,!b) := by
  rcases split with all | ⟨v,w,u,t,e,m,q⟩
  · obtain ⟨z,ez,g⟩ := redFinish B s D hd h hr
    refine ⟨z,true,ez,g.congr ?_⟩
    intro a
    rw [palette_iff h.ends.2]
    unfold Area
    grind
  · have ne : l ≠ r := by
      have a := t.ends.1
      have b := q.ends.1
      grind
    have a := (redSnakes B s D (t.rev s) d hd).1
    obtain ⟨b,g⟩ := blueFinish B s (hr ne) q m
    refine ⟨r,b,.inr rfl,(a.joinMarked g (by grind [Area,Red,Core,Back,Done])
      (slide e)).congr ?_⟩
    intro x
    rw [palette_iff h.ends.2]
    simp

theorem palettePath (s : ∀ {i j}, R i j → R j i) (D J : Bool)
    (hd : d ∈ B l) (h : Hamilton S R l r) (hr : l ≠ r → B r = [])
    (split : SplitRows S T R l r) :
    Hamilton (Palette S T r B D J) (Next R) (W l d false) (B1 r) := by
  obtain ⟨z,b,e,g⟩ := paletteMark s D hd h hr split
  cases J with
  | false => exact g.path
  | true =>
    have p : Hamilton (Keep S) (Next R) (K z b) (K z (!b)) := by
      rcases e with rfl|rfl
      · exact keepPath h s b
      · exact keepPath (h.rev s) s b
    have dis : ∀ x, Palette S T r B D false x → Keep S x → False := by
      rintro ⟨z,u,c⟩ f ⟨_,e⟩
      change u = .fixed at e
      subst u
      simp [Palette] at f
    apply (g.splice p dis (front (by nofun) rfl rfl)
      (front (by nofun) rfl rfl)).congr
    intro v
    rw [palette_iff h.ends.2,palette_iff h.ends.2]
    simp

end Pivot.Rim
