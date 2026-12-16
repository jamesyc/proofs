module
public import Pivot.Chain.Rim

/-!
# Rows reaching the terminal vertex

A four-corner cycle in each blue row allows square splices even when
the live backward labels are unrelated from one row to the next. The
suffix on the far side of the entry row can therefore be traversed in
either of two orientations. A marked edge at the last row is preserved.
-/
@[expose] public section
namespace Pivot.Rim

variable {α : Type} {R : α → α → Prop} (B : α → List Nat)
  {w r u : α} {S : α → Prop}

theorem blueAP (R : α → α → Prop) (z : α) :
    Marked (Blue B z) (Next R) (A z) (P z) (A z) (X z) := by
  have q := (corePath B R z).join (Hamilton.singleton (P z) _)
    (by grind [Core,Back]) (front (by nofun) rfl rfl)
  exact ((Hamilton.singleton (A z) _).markJoin q
    (by grind [Core,Back]) (front (by nofun) rfl rfl)).congr (by grind [Blue])

theorem blueAX (s : ∀ {i j}, R i j → R j i) (z : α) :
    Marked (Blue B z) (Next R) (A z) (X z) (P z) (Y z) := by
  have q := (Hamilton.singleton (A z) (Next R)).join (Hamilton.singleton (P z) _)
    (by grind) (rung (by decide))
  exact (q.markJoin ((corePath B R z).rev (sym s))
    (by grind [Core,Back]) (front (by nofun) rfl rfl)).congr (by grind [Blue])

theorem blueYP (s : ∀ {i j}, R i j → R j i) (z : α) :
    Marked (Blue B z) (Next R) (Y z) (P z) (X z) (A z) := by
  have q := (Hamilton.singleton (A z) (Next R)).join (Hamilton.singleton (P z) _)
    (by grind) (rung (by decide))
  exact (((corePath B R z).rev (sym s)).markJoin q
    (by grind [Core,Back]) (front (by nofun) rfl rfl)).congr (by grind [Blue])

/-- Three usable end pairs for an entire suffix starting at w. -/
theorem blueSuffix (s : ∀ {i j}, R i j → R j i) (h : Hamilton S R w u) :
    Hamilton (Area S (Blue B)) (Next R) (A w) (X w) ∧
    Hamilton (Area S (Blue B)) (Next R) (Y w) (P w) ∧
    Hamilton (Area S (Blue B)) (Next R) (A w) (P w) := by
  refine h.inductRows (fun T z _ =>
    Hamilton (Area T (Blue B)) (Next R) (A z) (X z) ∧
    Hamilton (Area T (Blue B)) (Next R) (Y z) (P z) ∧
    Hamilton (Area T (Blue B)) (Next R) (A z) (P z)) ?_ ?_
  · intro z
    have eq : ∀ v, Blue B z v ↔ Area (fun a => a = z) (Blue B) v := by
      grind [Blue,Core,Back,Area]
    exact ⟨(blueAX B s z).path.congr eq,(blueYP B s z).path.congr eq,
      (blueAP B R z).path.congr eq⟩
  · intro x y z T hx e q ih
    have dis : ∀ v, Blue B x v → Area T (Blue B) v → False :=
      fun v hv ht => hx (blueRow B hv ▸ ht.1)
    have eq := blueArea B x T
    have a := ih.1.rev (sym s)
    have p := ih.2.1.rev (sym s)
    exact ⟨((blueAX B s x).splice p dis (slide e) (slide (s e))).congr eq,
      ((blueYP B s x).splice a dis (slide e) (slide (s e))).congr eq,
      ((blueAP B R x).splice ih.1 dis (slide e) (slide (s e))).congr eq⟩

/-- The end containing the two ordinary first steps can absorb any
suffix on its Y-P edge. -/
theorem finishA (s : ∀ {i j}, R i j → R j i) (hr : B r = [])
    (h : Hamilton S R r u) :
    Marked (fun v => Area S (Blue B) v ∨ Done r v) (Next R)
      (A r) (B1 r) (X r) (Y r) := by
  let Arm := fun v : V α => v = Y r ∨ v = P r ∨
    Area (fun x => S x ∧ x ≠ r) (Blue B) v
  have arm : Hamilton Arm (Next R) (Y r) (P r) := by
    have q := (Hamilton.singleton (Y r) (Next R)).markJoin (Hamilton.singleton (P r) _)
      (by grind) (front (by nofun) rfl rfl)
    by_cases n : r = u
    · subst u
      have a := h.sole
      exact q.path.congr (by grind [Area])
    obtain ⟨x,e,g⟩ := h.uncons n
    exact (q.splice (blueSuffix B s g).2.1 (by grind [Area])
      (slide e) (slide (s e))).congr (by grind)
  have ab := (Hamilton.singleton (A r) (Next R)).join (Hamilton.singleton (B0 r) _)
    (by grind) (front (by nofun) rfl rfl)
  have ax := ab.join (Hamilton.singleton (X r) _) (by grind)
    (front (by nofun) rfl rfl)
  have yb := arm.join (Hamilton.singleton (B1 r) _) (by grind [Area])
    (front (by nofun) rfl rfl)
  have a := h.ends.1
  have no : ∀ v, ¬ Back B r v := by simp [Back,hr]
  exact (ax.markJoin yb (by grind [Area]) (rung (by decide))).congr
    (by grind [Area,Blue,Core,Done])

theorem finishP (R : α → α → Prop) (hr : B r = []) :
    Marked (fun v => Blue B r v ∨ Done r v) (Next R)
      (P r) (B1 r) (Y r) (X r) := by
  have py := (Hamilton.singleton (P r) (Next R)).join (Hamilton.singleton (Y r) _)
    (by grind) (front (by nofun) rfl rfl)
  have xa := (Hamilton.singleton (X r) (Next R)).join (Hamilton.singleton (A r) _)
    (by grind) (front (by nofun) rfl rfl)
  have xb := xa.join (donePath R r) (by grind [Done]) (front (by nofun) rfl rfl)
  exact (py.markJoin xb (by grind [Done]) (rung (by decide))).congr
    (by simp only [Blue,Core,Back,hr,List.not_mem_nil]; grind)

def Reserved (R : α → α → Prop) (C : V α → Prop) (x r : α) (b : Bool) : Prop :=
  ∃ c : Bool, Marked C (Next R) (x,.move,b) (B1 r) (r,.center,c) (r,.center,!c)

/-- Run the prefix backwards after leaving the entry row; either start
label is possible independently of the number of preceding rows. -/
theorem finishPrefix (s : ∀ {i j}, R i j → R j i) (h : Hamilton S R w r) :
    B r = [] → ∀ b, Reserved R (fun v => Area S (Blue B) v ∨ Done r v) w r b := by
  refine h.inductRows (fun T x z => B z = [] → ∀ b, Reserved R
    (fun v => Area T (Blue B) v ∨ Done z v) x z b) ?_ ?_
  · intro z hz b
    cases b
    · exact ⟨false,finishA B s hz (Hamilton.singleton z R)⟩
    · exact ⟨true,(finishP B R hz).congr (by grind [Area,Blue,Core,Back])⟩
  · intro x y z T hx e h ih hz b
    have n : x ≠ z := fun a => hx (a.symm ▸ h.ends.2)
    obtain ⟨c,g⟩ := ih hz (!b)
    have p : Hamilton (Blue B x) (Next R) (x,.move,b) (x,.move,!b) := by
      cases b
      · exact (blueAP B R x).path
      · exact (blueAP B R x).path.rev (sym s)
    exact ⟨c,(p.joinMarked g (by grind [Blue,Core,Back,Area,Done])
      (slide e)).congr (by grind [blueArea])⟩

theorem blueFinish (s : ∀ {i j}, R i j → R j i) (hr : B r = [])
    (h : Hamilton S R r u) (hw : S w) :
    Reserved R (fun v => Area S (Blue B) v ∨ Done r v) w r false := by
  by_cases rw : r = w
  · subst w
    exact ⟨false,finishA B s hr h⟩
  obtain ⟨p,T,U,t,g,dis,em,e⟩ := h.cutBefore hw rw
  have a := (blueSuffix B s g).2.2
  obtain ⟨b,q⟩ := finishPrefix B s (t.rev s) hr true
  exact ⟨b,(a.joinMarked q (by grind [Area,Blue,Core,Back,Done])
    (slide (s e))).congr (by grind [Area])⟩

end Pivot.Rim
