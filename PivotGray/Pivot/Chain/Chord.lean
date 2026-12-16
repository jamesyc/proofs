module
public import Pivot.Chain.Bookmarks

/-!
# The two exceptional hosts requiring a temporary chord

The mark for an F row can be retained even when an A sheet is
reserved on the other side. The two pieces of each order below are
genuine paths. The sole artificial step is replaced by the reserved
sheet when the rows are assembled.
-/
@[expose] public section
namespace Pivot
open Detour Line

/-- Remove both ends of an odd path and run a reflected two-rail
listing through the remaining rows. -/
theorem middle_ladder {A : Type} {S : A → Prop} {R : A → A → Prop}
    {x y : A} {xs : List A}
    (nd : xs.Nodup) (mem : ∀ i, i ∈ xs ↔ S i) (step : Steps R xs)
    (hd : xs.head? = some x) (tl : xs.getLast? = some y)
    (len : 2 < xs.length) (odd : xs.length % 2 ≠ 0) :
    ∃ u v, R x u ∧ R v y ∧ Hamilton
      (fun z : A × Bool => S z.1 ∧ z.1 ≠ x ∧ z.1 ≠ y) (StripAdj R) (u,false) (v,true) := by
  obtain ⟨zs,rfl⟩ := List.head?_eq_some_iff.mp hd
  have tail : zs.getLast? = some y := by
    cases zs with
    | nil => simp at len
    | cons => simpa using tl
  obtain ⟨ws,rfl⟩ := List.getLast?_eq_some_iff.mp tail
  simp only [List.length_cons,List.length_append,List.length_nil] at len odd
  obtain ⟨u,hu⟩ : ∃ u, ws.head? = some u := by
    cases ws with
    | nil => simp at len
    | cons u us => exact ⟨u,rfl⟩
  obtain ⟨v,hv⟩ : ∃ v, ws.getLast? = some v := by
    cases e : ws.getLast? with
    | none => have : ws = [] := List.getLast?_eq_none_iff.mp e
              simp [this] at len
    | some a => exact ⟨a,rfl⟩
  obtain ⟨nx,n⟩ := List.nodup_cons.mp nd
  obtain ⟨nw,_,sep⟩ := List.nodup_append.mp n
  have sl : Steps R (ws ++ [y]) := (Steps.split (xs := [x]) step).2
  have sx : R x u := ((Across.seam (xs := [x]) (x := x) rfl hu).before [y]).step
    (by simpa using step)
  have sy : R v y := (Across.seam hv (ys := [y]) (y := y) rfl).step sl
  obtain ⟨c,cy,hc⟩ := alternateColor nw hv false
  have eq := alternating_ends c hc hu hv
  have path := ladderSnake nw sl.split.1 hu hv c hc
  rw [eq,ite_eq_right (show ¬ ws.length % 2 = 0 by omega),cy] at path
  refine ⟨_,_,sx,sy,path.congr ?_⟩
  intro z
  change z.1 ∈ ws ↔ S z.1 ∧ z.1 ≠ x ∧ z.1 ≠ y
  rw [← mem,List.mem_cons,List.mem_append,List.mem_singleton]
  constructor
  · intro m
    exact ⟨.inr (.inl m),fun e => nx (List.mem_append.mpr (.inl (e ▸ m))),
      fun e => sep _ m y (by simp) e⟩
  · rintro ⟨h,a,b⟩; exact (h.resolve_left a).resolve_right b

namespace Ring
variable {k : Nat}

theorem two_across {S : State k → Prop} {a b : Nat} {x y : State k} (ne : a ≠ b)
    (h : Hamilton (fun z : State k × Bool => S z.1) (StripAdj Flip) (x,false) (y,true)) :
    Hamilton (Layer S (fun i => i = a ∨ i = b)) Flip (addFirst a x) (addFirst b y) := by
  let f : Bool → Nat := fun i => if i then b else a
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j
    cases i <;> cases j <;> simp [f,ne,Ne.symm ne]
  have lift : Hamilton (fun z : State k × Nat => S z.1 ∧ (z.2 = a ∨ z.2 = b))
      (StripAdj Flip) (x,a) (y,b) := by
    apply h.map (fun z => (z.1,f z.2))
    · intro i _ j _ e
      have q := Prod.mk.inj e
      exact Prod.ext q.1 (inj _ _ q.2)
    · rintro i _ j _ (⟨p,q⟩ | ⟨p,q⟩)
      · exact .inl ⟨p,congrArg f q⟩
      · exact .inr ⟨p,fun e => q (inj _ _ e)⟩
    · rintro ⟨z,d⟩
      change (S z ∧ (d = a ∨ d = b)) ↔ _
      constructor
      · rintro ⟨hz,rfl | rfl⟩
        · exact ⟨(z,false),hz,rfl⟩
        · exact ⟨(z,true),hz,rfl⟩
      · rintro ⟨⟨w,i⟩,hw,eq⟩
        have ed : f i = d := congrArg Prod.snd eq
        have ew : w = z := congrArg Prod.fst eq
        subst w; subst d
        exact ⟨hw,by cases i <;> simp [f]⟩
  exact lay_path lift

def Rail (S : State k → Prop) (a : Nat) := Layer S (fun i => i = a)

theorem rail_path {S : State k → Prop} {x y : State k} (p : Hamilton S Flip x y)
    (a : Nat) : Hamilton (Rail S a) Flip (addFirst a x) (addFirst a y) := by
  apply p.map (addFirst a) (fun _ _ _ _ h => (addFirst_inj h).2)
    (fun _ _ _ _ h => rest_flip _ h)
  intro z
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,t,by rw [← h,addFirst_eta]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl⟩

theorem rail_one (x : State k) (a : Nat) :
    Hamilton (Rail (fun z => z = x) a) Flip (addFirst a x) (addFirst a x) :=
  rail_path (Hamilton.singleton x Flip) a

variable (P : Ring k) {A F : Nat → Prop}

/-- There are three first exits, and the middle rail can be run
from one end to the other without repeating a row. -/
theorem bare_chord {b d : Nat} (hb : P.ExtraFirst b) (hd : P.ExtraFirst d)
    (bd : b ≠ d) (three : ∀ i, Exit P.G 0 i → i = P.a ∨ i = b ∨ i = d)
    (only : onlyFirst P.G) (bare : P.base.Bare) (odd : k % 2 = 0)
    (chord : ∀ i, A i ↔ i = b) (none : ∀ e, ¬ F e) : P.Ready A F P.l P.E := by
  obtain ⟨xs,nd,mem,s,h,t,len⟩ := P.base.bare_listing bare
  have hk := P.size
  have m : ∀ i, i ∈ xs ↔ P.B.Valid i := mem
  obtain ⟨x,y,lx,yr,p⟩ := middle_ladder nd m s (x := P.L) (y := P.R) h t
    (by omega) (by omega)
  have mid := two_across (S := fun z => P.B.Valid z ∧ z ≠ P.L ∧ z ≠ P.R) hb.1 p
  have a := rail_one P.L P.a
  have drow := rail_path (show Hamilton P.B.Valid Flip P.L P.R from ⟨xs,nd,m,s,h,t⟩) d
  have bR := rail_one P.R b
  have bL := rail_one P.L b
  have aR := rail_one P.R P.a
  have ab := hb.1
  have ad := hd.1
  have ports := P.ports_ne
  have left := (a.join drow (by simp only [Rail,Layer]; grind)
    (first_flip _ (Ne.symm ad))).join bR (by simp only [Rail,Layer]; grind)
    (first_flip _ (Ne.symm bd))
  have right := (bL.join mid (by simp only [Rail,Layer]; grind)
    (rest_flip _ lx)).join aR (by simp only [Rail,Layer]; grind) (rest_flip _ yr)
  rw [P.left_eq] at left
  rw [P.break_eq] at right
  obtain ⟨left⟩ := Tour.exists_of left
  obtain ⟨right⟩ := Tour.exists_of right
  refine P.ready_chord (d := true) chord left right ?_ ?_ (fun e he => (none _ he).elim)
  · simp only [Rail,Layer]; grind
  · intro z
    rw [← P.exits_only only]
    have letters : Exit P.G 0 (z 0) ↔ z 0 = P.a ∨ z 0 = b ∨ z 0 = d := by
      refine ⟨three _,?_⟩
      rintro (e | e | e) <;> rw [e]
      · exact P.exit_a
      · exact hb.2
      · exact hd.2
    have vl : P.B.Valid P.L := P.base.valid_left
    have vr : P.B.Valid P.R := P.base.valid_right
    simp only [Rail,Other,Layer,letters]
    grind

/-- In a mixed host the green box is traversed out and back.
All supplementary terminal copies are retained throughout. -/
theorem green_chord (h : H k) (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    (simple : P.SingleSteps) (wide : ¬ Binary P.G P.l P.c 0)
    {e b : Nat} (he : P.LastExit e) (hb : P.ExtraFirst b)
    (two : ∀ i, Exit P.G 0 i → i = P.a ∨ i = b)
    (chord : ∀ i, A i ↔ i = b) (live : ∀ f, F f → P.LastExit f) :
    P.Ready A F P.l P.E := by
  obtain ⟨w,x,y,z,r,wx,g,_,_⟩ := P.three_parts h he
  have blue : ∀ y, P.Blue y ↔ y = P.R :=
    fun y => ⟨P.blue_single simple,fun eq => eq.symm ▸ P.right_blue⟩
  have finish := P.exits_row blue hb.2 P.exit_a hb.1
  have enter := rail_path r P.a
  have back := rail_path (r.rev Flip.symm) b
  rw [P.left_eq] at enter
  rw [P.break_eq] at finish
  obtain ⟨l⟩ := Tour.exists_of enter
  obtain ⟨r⟩ := Tour.exists_of back
  obtain ⟨last⟩ := Tour.exists_of finish
  obtain ⟨m,marks⟩ := P.return_green g wide P.left_usable (P.exits_usable hb.2) (Ne.symm hb.1)
  have d : ∀ z, Rail P.Rest P.a z → Layer P.Green P.Usable z → False :=
    fun _ t g => t.1.2 g.1.1
  have d' : ∀ z, Rail P.Rest P.a z ∨ Layer P.Green P.Usable z → Rail P.Rest b z → False := by
    rintro z (h | h) t
    · exact hb.1 (t.2.symm.trans h.2)
    · exact t.1.2 h.1.1
  let left := (l.join m d (rest_flip _ wx)).join r d' (rest_flip _ wx.symm)
  refine P.ready_chord (d := false) chord left last ?_ ?_ ?_
  · rintro z ((t | g) | t) u
    · exact t.1.2 u.1.1
    · exact P.blue_not_green u.1 g.1
    · exact t.1.2 u.1.1
  · intro z
    rw [← P.all_layers nj ni]
    have letters : Exit P.G 0 (z 0) ↔ z 0 = P.a ∨ z 0 = b := by
      refine ⟨two _,?_⟩
      rintro (e | e) <;> rw [e]
      · exact P.exit_a
      · exact hb.2
    simp only [Other,Rail,Layer,letters]
    grind
  · exact fun e fe =>
      .inl (((marks e (live _ fe)).after l d (rest_flip _ wx)).before r d' (rest_flip _ wx.symm))

end Ring
end Pivot
