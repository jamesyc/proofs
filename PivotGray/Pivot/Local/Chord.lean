module
public import Pivot.Local.Twin

/-!
# The parity correction at a puncture

Delete the row of the missing X-copy temporarily. Its surviving A-copy
will close a path beginning and ending on A. If the ordinary snake has
the wrong parity, use a same-colour edge, orienting the remaining row
order so that a correction perimeter never separates the two triangles.
-/
@[expose] public section
namespace Pivot.Corridor
open Letter
variable {α : Type} {R : α → α → Prop} {S T O : α → Prop}
    {a b c d g h x y t w u : α} {Z : Letter} {f : α → Bool}

private theorem chordFirst (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a))
    (tw : S w) (xw : x ≠ w) (edge : R x w) (same : f x = f w)
    (xh : x ≠ h) (wh : w ≠ h) :
    Sweep a b Z S R (x,paint (f x)) (y,paint (f y)) := by
  obtain ⟨p,L,U,left,right,ds,em,e⟩ := v.cutBefore tw xw
  have pg : p ≠ g := fun eq => wh (e.1.2.mp eq)
  have before := perimeterTrack left sym hz pair xh pg (f x)
  have after := snakeTrackInv right sym a b hz
  exact (before.join after ds (.inl ⟨edge,by simp [same]⟩)).congr em

/-- Correct an internal chord. Its endpoints must avoid the second
triangle in the chosen orientation of the list. -/
theorem chordTrack (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a))
    (st : S t) (sw : S w) (tw : t ≠ w) (edge : R t w) (same : f t = f w)
    (th : t ≠ h) (wh : w ≠ h) :
    Sweep a b Z S R (x,paint (f x)) (y,paint (f y)) := by
  refine v.inductRows (fun V p q => V t → V w →
      Sweep a b Z V R (p,paint (f p)) (q,paint (f q))) ?_ ?_ st sw
  · intro p et ew; exact (tw (et.trans ew.symm)).elim
  · intro p r q U np e tail ih st' sw'
    have path := (Hamilton.singleton p (Track R g h f)).join tail
      (by rintro _ rfl z; exact np z) e
    rcases st' with eq | lt
    · subst p
      exact chordFirst path sym hz pair sw' tw edge same th wh
    rcases sw' with eq | lw
    · subst p
      exact chordFirst path sym hz pair (.inr lt) (Ne.symm tw) (sym edge) same.symm wh th
    exact (rungSweep (R := R) a b p sym hz (f p)).join (ih lt lw)
      (by rintro _ rfl u; exact np u)
      (.inl ⟨e.1.1,congrArg paint (Bool.eq_not_of_ne (Ne.symm e.2)).symm⟩)

/-- The correcting chord ends at the puncture itself. A suffix perimeter
returns to its first row, from which the chord closes the traversal. -/
theorem chordToGap (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a)) (yg : y ≠ g)
    (st : S t) (fx : f x = true) (ft : f t = false) (th : t ≠ h) :
    Sweep a b Z S R (x,A) (t,A) := by
  have xt : x ≠ t := by intro e; subst t; simp [fx] at ft
  obtain ⟨p,L,U,left,right,ds,em,e⟩ := v.cutBefore st xt
  have before := snakeTrack left sym a b hz
  have after := perimeterTrack right sym hz pair th yg (f t)
  have path := (before.join after ds (.inl ⟨e.1.1,
    congrArg paint (Bool.eq_not_of_ne (Ne.symm e.2)).symm⟩)).congr em
  simpa [fx,ft,paint] using path

/-- Restore the single surviving vertex at u, then open at the tag. -/
private theorem closeGap (sym : ∀ {x y}, R x y → R y x)
    (sa : S a) (nu : ¬ S u) (ux : R u x) (yu : R y u)
    (path : Sweep a b Z S R (x,A) (y,A)) :
    Hamilton (fun z => Twin a b S z ∨ z = (u,A)) (StripAdj R) (a,P) (a,Z) := by
  have tag := path.2 sa
  exact (tag.join (Hamilton.singleton (u,A) (StripAdj R)) (by rintro _ h rfl; exact nu h.1)
    (.inl ⟨yu,rfl⟩)).close (fun h => StripAdj.symmOf sym h) (.inl ⟨ux,rfl⟩)

private theorem solveChosen (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a))
    (sa : S a) (nu : ¬ S u) (ux : R u x) (yu : R y u) (yg : y ≠ g)
    (fx : f x = true) (fy : f y = true) (fu : f u = false)
    (st : S t ∨ t = u) (sw : S w ∨ w = u)
    (tw : t ≠ w) (edge : R t w) (same : f t = f w) (th : t ≠ h) (wh : w ≠ h) :
    Hamilton (fun z => Twin a b S z ∨ z = (u,A)) (StripAdj R) (a,P) (a,Z) := by
  rcases st with st | rfl <;> rcases sw with sw | rfl
  · have path := chordTrack v sym hz pair st sw tw edge same th wh
    apply closeGap sym sa nu ux yu
    simpa [fx,fy,paint] using path
  · exact closeGap sym sa nu ux edge (chordToGap v sym hz pair yg st fx (same.trans fu) th)
  · exact closeGap sym sa nu ux (sym edge)
      (chordToGap v sym hz pair yg sw fx (same.symm.trans fu) wh)
  · exact (tw rfl).elim

/-- Parity-free statement for the remaining order after deleting the
punctured position. One of its ends may be replaced by a chord-neighbour
of the gap. -/
theorem twoTrianglesGap (v : Hamilton S (Linked R a b) x y)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (sa : S a) (sb : S b) (nu : ¬ S u)
    (ux : R u x) (yu : R y u) (xb : x ≠ b) (ya : y ≠ a)
    (odd : OddEdge (fun z => S z ∨ z = u) R) :
    Hamilton (fun z => Twin a b S z ∨ z = (u,A)) (StripAdj R) (a,P) (a,Z) := by
  classical
  obtain ⟨c,cy,col⟩ := v.alternatingLast true
  let f : α → Bool := fun z => if z = u then false else c z
  have eq : ∀ z, S z → f z = c z := by
    intro z sz
    have zu : z ≠ u := fun e => nu (e ▸ sz)
    simp [f,zu]
  have path : Hamilton S (Track R a b f) x y := by
    apply col.monoEdges
    intro p sp q sq e
    exact ⟨e.1,by rw [eq p sp,eq q sq]; exact e.2⟩
  have fy : f y = true := (eq y v.ends.2).trans cy
  have fu : f u = false := by simp [f]
  by_cases fx : f x = true
  · obtain ⟨t,w,st,sw,tw,edge,same⟩ := odd f
    by_cases avoid : t ≠ b ∧ w ≠ b
    · exact solveChosen path sym hz (.inl ⟨rfl,rfl⟩) sa nu ux yu ya fx fy fu
        st sw tw edge same avoid.1 avoid.2
    have ab : f a ≠ f b := by
      obtain ⟨p,_,_,_,_,_,_,e⟩ := path.cutBefore sb xb
      have pa := e.1.2.mpr rfl
      exact pa ▸ e.2
    have rev := path.transpose (Q := Track R b a f) (fun e => Track.back sym e)
    exact solveChosen rev sym hz (.inr ⟨rfl,rfl⟩) sa nu (sym yu) (sym ux) xb fy fx fu
      st sw tw edge same (by grind) (by grind)
  · have snake := snakeTrackInv path sym a b hz
    apply closeGap sym sa nu ux yu
    simpa [Bool.eq_false_iff.mpr fx,fy,paint] using snake

/-- A band having only two triangles has the required linked order
after opening the cycle at the puncture. -/
theorem Band.shortGap (v : Band T O R a b c d) (ou : O u)
    (short : ∀ z, T z → z = a ∨ z = b)
    (odd : OddEdge (fun z => T z ∨ O z) R) (hz : Rail Z) :
    Hamilton (Without (Cell T O) u) (StripAdj R) (a,P) (a,Z) := by
  have ta := v.triangles.ends.1
  have tb := v.triangles.ends.2
  have ord : ∀ z, O z → z ≠ a ∧ z ≠ b := by
    intro z oz
    exact ⟨fun e => v.apart _ ta (e ▸ oz),fun e => v.apart _ tb (e ▸ oz)⟩
  have em : ∀ z, T z ↔ z = a ∨ z = b :=
    fun z => ⟨short z,fun h => h.elim (fun e => e.symm ▸ ta) (fun e => e.symm ▸ tb)⟩
  have ab : R a b := by
    obtain ⟨t,e,r⟩ := v.triangles.uncons v.distinct
    have t' := (short t r.ends.1.1).resolve_left r.ends.1.2
    exact t' ▸ e
  have triangles : Hamilton T (Linked R a b) a b := by
    exact ((Hamilton.singleton a (Linked R a b)).join (Hamilton.singleton b _)
      (by rintro _ rfl eq; exact v.distinct eq) ⟨ab,⟨fun _ => rfl,fun _ => rfl⟩⟩).congr
        (fun z => (em z).symm)
  have ordinary : Hamilton O (Linked R a b) c d :=
    v.ordinary.monoEdges fun p op q oq e => ⟨e,iff_of_false (ord p op).1 (ord q oq).2⟩
  have path := triangles.join ordinary v.apart
    ⟨v.out,iff_of_false (Ne.symm v.distinct) (ord _ v.ordinary.ends.1).2⟩
  have close : Linked R a b d a :=
    ⟨v.close,iff_of_false (ord _ v.ordinary.ends.2).1 v.distinct⟩
  obtain ⟨y,rot,back⟩ := path.rotateFrom close (show T u ∨ O u from .inr ou)
  have ua := (ord _ ou).1
  have ub := (ord _ ou).2
  have uy : u ≠ y := by
    rintro rfl
    exact ua (rot.sole a (.inl ta)).symm
  obtain ⟨x,front,tail⟩ := rot.uncons uy
  have odd' : OddEdge (fun z => ((T z ∨ O z) ∧ z ≠ u) ∨ z = u) R := by
    intro f
    obtain ⟨i,j,si,sj,ij,e,same⟩ := odd f
    exact ⟨i,j,by grind,by grind,ij,e,same⟩
  have corr := twoTrianglesGap tail v.sym hz ⟨.inl ta,Ne.symm ua⟩
    ⟨.inl tb,Ne.symm ub⟩ (fun h => h.2 rfl) front.1 back.1
    (fun e => ua (front.2.mpr e)) (fun e => ub (back.2.mp e)) odd'
  apply corr.congr
  rintro ⟨w,k⟩
  simp only [Twin,Without,Cell,Full,Plain,Prod.mk.injEq,← em]
  by_cases wu : w = u
  · subst w
    have nu : ¬ T u := fun e => v.apart _ e ou
    cases k <;> simp [Rail,nu,ou]
  · simp only [wu,false_and,or_false]
    grind

/-- Terminal rail marks. Only the case of two triangles with an
ordinary puncture needs any edge beyond the prescribed cycle. -/
theorem Band.terminalRailGap (v : Band T O R a b c d) (au : a ≠ u) (bu : b ≠ u)
    (shortOdd : (∀ z, T z → z = a ∨ z = b) → OddEdge (fun z => T z ∨ O z) R)
    (hz : Rail Z) :
    Hamilton (Without (Cell T O) u) (StripAdj R) (a,P) (a,Z) := by
  by_cases tri : T u
  · exact v.terminalTriGap tri au bu hz
  by_cases ordinary : O u
  · by_cases long : ∃ t, T t ∧ t ≠ a ∧ t ≠ b
    · obtain ⟨j,i,hj,hi,q⟩ := ordinaryGap v.ordinary ordinary v.sym
      exact v.terminalOrdSweep ordinary hz hi hj q (.inl long)
    have short : ∀ z, T z → z = a ∨ z = b := by
      intro z tz
      exact Classical.byContradiction fun e =>
        long ⟨z,tz,fun h => e (.inl h),fun h => e (.inr h)⟩
    exact v.shortGap ordinary short (shortOdd short) hz
  exact noPuncture (v.terminalRail hz) (fun z => z.elim tri (fun o => ordinary o.1))

end Pivot.Corridor
