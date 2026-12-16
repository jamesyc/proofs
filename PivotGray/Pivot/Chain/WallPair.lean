module
public import Pivot.Chain.WallPlain
public import Pivot.Local.RailMark
public import Pivot.Local.Colour

/-! # Splicing the last two exterior rows

Over the ordinary right row the sheet omitting its right state is
inserted at one marked edge of the final row. After merging this pair,
the usual alternating order works for either orientation of entry.
-/
@[expose] public section
namespace Pivot.Wall
open Line
noncomputable section
variable {k m : Nat} (W : Wall k m)

abbrev row := W.D.row (fun y => (W.net y).Valid)
abbrev bothRows (z) := W.row W.A z ∨ W.row W.B z

theorem apart {x y} (e : x ≠ y) (z) (hx : W.row x z) (hy : W.row y z) : False := by
  obtain ⟨u,_,rfl⟩ := hx
  obtain ⟨v,_,eq⟩ := hy
  exact e (W.D.paste_inj eq).2.symm

theorem finishPair (pair : Hamilton W.bothRows Flip
    (W.D.paste W.R W.A) (W.D.paste W.E W.B)) :
    Hamilton W.G.Valid Flip W.P.l W.P.E := by
  obtain ⟨S,T,rows,endB,ds,em,ab⟩ := W.outer
  have only : ∀ j, T j → j = W.B := endB.sole
  have inB := endB.ends.1
  have sA := rows.ends.2
  have earlier : ∀ i, S i → i ≠ W.B := fun _ h e => ds _ h (e.symm ▸ inB)
  let F := fun y z => W.row y z ∨ y = W.A ∧ W.row W.B z
  have eq : ∀ z, W.bothRows z ↔ F W.A z := by simp [bothRows,F]
  have old : ∀ y, y ≠ W.A → ∀ z, W.row y z ↔ F y z := by
    intro y ne z
    simp [F,ne]
  have easy := (W.D.row_path (F := fun y => (W.net y).Valid) (y := W.A)
    (W.listing W.A)).join (W.D.row_path (F := fun y => (W.net y).Valid) (y := W.B) W.lastER)
    (W.apart ab.ne) (W.D.flip_hi _ ab)
  have plan : Weave.Plan S Flip W.A F Flip (W.D.paste W.L) (W.D.paste W.R)
      (fun z => z = W.D.paste W.E W.B) := by
    refine ⟨?_,?_,⟨_,rfl,easy.congr eq⟩,⟨_,rfl,pair.congr eq⟩,
      fun _ _ _ _ h => W.D.flip_hi _ h,fun _ _ _ _ h => W.D.flip_hi _ h⟩
    · rintro x hx y hy ne z (u | ⟨ex,u⟩) (v | ⟨ey,v⟩)
      · exact W.apart ne z u v
      · exact W.apart (earlier _ hx) z u v
      · exact W.apart (Ne.symm (earlier _ hy)) z u v
      · exact ne (ex.trans ey.symm)
    · intro y _ ne
      exact (W.D.row_path (F := fun t => (W.net t).Valid) (y := y)
        (W.listing y)).congr (old y ne)
  have path := plan.weave_to Flip.symm rows
  have init : W.D.paste W.L W.X = W.P.l := W.D.paste_eta W.P.l
  rw [init,W.finalPaste] at path
  apply path.congr
  intro z
  rw [← W.G.rows_valid W.D]
  constructor
  · rintro ⟨y,h,(p|⟨_,p⟩)⟩
    · exact ⟨y,(em _).mp (.inl h),p⟩
    · exact ⟨W.B,(em _).mp (.inr inB),p⟩
  · rintro ⟨y,h,p⟩
    rcases (em _).mpr h with g | g
    · exact ⟨y,g,.inl p⟩
    · have e := only _ g
      subst y
      exact ⟨W.A,sA,.inr ⟨rfl,p⟩⟩

abbrev Before (p) := W.M.Valid p ∧ p ≠ W.R
abbrev After (p) := W.N.Valid p ∧ p ≠ W.R
abbrev center := addLast W.v W.e

theorem right_as_last : W.R = addLast W.u W.e := by
  have eq : W.R ∘ Fin.castAdd 1 = W.u := funext fun i => W.R_low _ (by simp)
  have p := addLast_eta W.R
  rw [eq,W.R_last] at p
  exact p.symm

theorem E_as_last : W.E = addLast W.v W.f := by
  have eq : W.E ∘ Fin.castAdd 1 = W.v := rfl
  have p := addLast_eta W.E
  have et : W.E (Fin.last k) = W.f := by
    rw [E,firstBreak,ite_eq_right (by simp [Nat.ne_of_gt W.kpos])]
  rw [eq,et] at p
  exact p.symm

theorem atFirst : Flip W.u W.v := by
  refine ⟨W.front,Ne.symm (W.downDiff _),?_⟩
  intro j hj
  have nz : j.val ≠ 0 := fun e => hj (Fin.ext e)
  simp [v,firstBreak,nz]

theorem enterCenter : Flip W.R W.center := by
  rw [W.right_as_last]
  exact addLast_flip (.inl ⟨W.atFirst,rfl⟩)

theorem pairAt {p q} (inside : Hamilton W.Before Flip p q)
    (host : Marked W.After Flip W.center W.E p q) :
    Hamilton W.bothRows Flip (W.D.paste W.R W.A) (W.D.paste W.E W.B) := by
  let f := fun y => W.D.row (fun y => fun x => (W.net y).Valid x ∧ x ≠ W.R) y
  have guest : Hamilton (f W.A) Flip (W.D.paste p W.A) (W.D.paste q W.A) :=
    W.D.row_path (F := fun y => fun x => (W.net y).Valid x ∧ x ≠ W.R) (y := W.A) inside
  have mark : Marked (f W.B) Flip (W.D.paste W.center W.B) (W.D.paste W.E W.B)
      (W.D.paste p W.B) (W.D.paste q W.B) :=
    Detour.imageMark host (fun z => W.D.paste z W.B)
      (fun _ _ _ _ e => (W.D.paste_inj e).1) (fun _ _ _ _ e => W.D.flip_lo _ e)
      (fun _ => Iff.rfl)
  have off : ∀ z, f W.B z → f W.A z → False := by
    rintro z ⟨x,_,rfl⟩ ⟨y,_,e⟩
    exact W.change.ne (W.D.paste_inj e).2
  have rest := mark.splice guest off (W.D.flip_hi _ W.change.symm)
    (W.D.flip_hi _ W.change)
  have lead := (Hamilton.singleton (W.D.paste W.R W.A) Flip).join
    (Hamilton.singleton (W.D.paste W.R W.B) Flip)
    (by rintro _ rfl e; exact W.change.ne (W.D.paste_inj e).2) (W.D.flip_hi _ W.change)
  have safe : ∀ y t, ¬ f y (W.D.paste W.R t) := by
    rintro _ _ ⟨x,⟨_,ne⟩,e⟩
    exact ne (W.D.paste_inj e).1
  refine (lead.join rest ?_ (W.D.flip_lo _ W.enterCenter)).congr ?_
  · rintro _ (rfl|rfl) (h|h) <;> exact safe _ _ h
  · intro z
    constructor
    · rintro ((rfl|rfl)|⟨x,⟨h,_⟩,e⟩|⟨x,⟨h,_⟩,e⟩)
      · exact .inl ⟨_,(W.listing _).ends.2,rfl⟩
      · exact .inr ⟨_,(W.listing _).ends.2,rfl⟩
      · exact .inr ⟨_,h,e⟩
      · exact .inl ⟨_,h,e⟩
    · rintro (⟨x,h,rfl⟩|⟨x,h,rfl⟩)
      · by_cases e : x = W.R
        · exact .inl (.inl (by rw [e]))
        · exact .inr (.inr ⟨x,⟨h,e⟩,rfl⟩)
      · by_cases e : x = W.R
        · exact .inl (.inr (by rw [e]))
        · exact .inr (.inl ⟨x,⟨h,e⟩,rfl⟩)

theorem finishAt {p q} (guest : Hamilton W.Before Flip p q)
    (host : Tagged W.After Flip W.center W.E p q) :
    Hamilton W.G.Valid Flip W.P.l W.P.E :=
  W.finishPair (host.elim (W.pairAt guest) (W.pairAt (guest.rev Flip.symm)))

end
end Pivot.Wall
