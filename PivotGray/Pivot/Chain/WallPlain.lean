module
public import Pivot.Chain.Lower
public import Pivot.Chain.RowStack

/-! # A single internal exit and no forward jump -/
@[expose] public section
namespace Pivot.Wall
open Line
noncomputable section
variable {k m : Nat} (W : Wall k m)

abbrev panel (x : State k) (y : State (m+1)) := W.D.paste (addLast x W.e) y
abbrev layer (z : State (k+1+(m+1))) := W.G.Valid z ∧ z W.t = W.e

theorem panel_valid (nj : ¬ HasJump W.G) (x : State k) (y : State (m+1)) :
    W.G.Valid (W.panel x y) ↔ W.rows.Valid y ∧ W.slope.Valid x := by
  have eq : ∀ i : Fin k, ∀ b ∈ W.slope.labels i,
      (W.net y).head (i.castAdd 1) b = W.M.head (i.castAdd 1) b := by
    intro i b mb
    cases e : W.G.head (W.core i) b with
    | none => exact (W.project_none y e).trans (W.project_none W.A e).symm
    | some z =>
      rcases W.D.onto z with ⟨u,rfl⟩ | ⟨j,rfl⟩
      · exact (W.project_lo y e).trans (W.project_lo W.A e).symm
      · exact (nj (W.extra_jump ⟨mb,j,e⟩)).elim
  have row_eq : ((W.net y).exterior (Line.terminal k)).Valid x ↔ W.slope.Valid x := by
    have parent : (∀ i, x i ∈ W.slope.labels i) →
        ((W.net y).exterior (Line.terminal k)).parent x = W.slope.parent x := by
      intro hx
      funext i
      exact congrArg (Line.terminal k).outside (eq i _ (hx i))
    exact ⟨fun h => ⟨h.1,by rw [← parent h.1]; exact h.2⟩,
      fun h => ⟨h.1,by rw [parent h.1]; exact h.2⟩⟩
  have pr := terminal_right (W.net y) (W.innerR y) x
  rw [W.R_last] at pr
  rw [panel,Net.pasted_valid]
  exact and_congr_right fun _ => pr.trans row_eq

theorem panel_cover (nj : ¬ HasJump W.G) (z) :
    W.layer z ↔ ∃ p : State k × State (m+1),
      RowStack.Block W.slope.Valid W.rows.Valid p ∧ W.panel p.1 p.2 = z := by
  constructor
  · rintro ⟨hz,eq⟩
    let x := z ∘ W.D.lo
    let y := z ∘ W.D.hi
    have ex : addLast (x ∘ Fin.castAdd 1) W.e = x := by
      rw [← show x (Fin.last k) = W.e from eq,addLast_eta]
    have ez : W.panel (x ∘ Fin.castAdd 1) y = z := by
      rw [panel,ex]; exact W.D.paste_eta z
    have ok := (W.panel_valid nj _ _).mp (show W.G.Valid (W.panel (x ∘ Fin.castAdd 1) y)
      from by rw [ez]; exact hz)
    exact ⟨(_,y),ok.symm,ez⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨(W.panel_valid nj _ _).mpr h.symm,
      (W.D.paste_lo _ _ (Fin.last k)).trans (addLast_high _ _)⟩

theorem panel_path (nj : ¬ HasJump W.G) :
    Hamilton W.layer Flip (W.panel W.u W.A) (W.panel W.v W.B) := by
  have ne : W.u ≠ W.l := fun e => W.downDiff W.front (congrFun e.symm _)
  have p := RowStack.adjacent (W.downListing.rev Flip.symm) ne (W.downSecond nj)
    Flip.symm Flip.symm (fun _ e => e.ne rfl) W.outerCycle (Flip.symm W.change)
    W.outerReverse W.outer
  refine p.map (fun z => W.panel z.1 z.2) ?_ ?_ (W.panel_cover nj)
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    have eq := W.D.paste_inj e
    exact Prod.ext (addLast_inj eq.1).1 eq.2
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    change (Flip x u ∧ y = v) ∨ (x = u ∧ Flip y v) at e
    rcases e with ⟨edge,rfl⟩ | ⟨rfl,edge⟩
    · exact W.D.flip_lo _ (addLast_flip (.inl ⟨edge,rfl⟩))
    · exact W.D.flip_hi _ edge

theorem right_low : W.right ∘ W.D.lo = W.C := by
  funext i
  exact W.P.ray_before _ _ (by simp; omega)

theorem firstSeam : Flip W.right (W.panel W.u W.A) := by
  have eq : W.D.paste W.C W.A = W.right := by
    rw [← W.right_low]; exact W.D.paste_eta _
  have edge : Flip W.C (addLast W.u W.e) := by
    conv => lhs; rw [← addLast_eta W.C]
    exact addLast_flip (.inr ⟨rfl,Ne.symm W.ef⟩)
  have step := W.D.flip_lo W.A edge
  rw [eq] at step
  exact step

theorem lastSeam : Flip (W.panel W.v W.B) W.P.E := by
  rw [← W.finalPaste]
  apply W.D.flip_lo
  have low : W.E ∘ Fin.castAdd 1 = W.v := rfl
  have high : W.E (Fin.last k) = W.f := by
    rw [E,firstBreak,ite_eq_right (by simp [Nat.ne_of_gt W.kpos])]
  conv => rhs; rw [← addLast_eta W.E,low,high]
  exact addLast_flip (.inr ⟨rfl,W.ef⟩)

theorem plain (nj : ¬ HasJump W.G) : Hamilton W.G.Valid Flip W.P.l W.P.E := by
  have p := (W.outsidePath nj).join (W.panel_path nj)
    (fun _ s t => s.2.1 t.2) W.firstSeam
  refine (p.join (Hamilton.singleton _ Flip) ?_ W.lastSeam).congr ?_
  · rintro _ (s | t) rfl
    · exact s.2.2 rfl
    · exact W.ef (t.2.symm.trans W.E_t)
  · intro z
    constructor
    · rintro ((s | t) | rfl)
      · exact s.1
      · exact t.1
      · exact W.P.valid_E
    · intro h
      by_cases e : z = W.P.E
      · exact .inr e
      by_cases f : z W.t = W.e
      · exact .inl (.inr ⟨h,f⟩)
      · exact .inl (.inl ⟨h,f,e⟩)

end
end Pivot.Wall
