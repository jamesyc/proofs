module
public import Pivot.Chain.Stripes

/-!
# Ordinary rows with no forward jump

If two green rows are available, the strip of all first letters
can be traversed with any prescribed boundary letters. When the
green box is a singleton, a triangle lies entirely in the part
before it. This pays for the prescribed parity without moving the
edge marked in the green row.
-/
@[expose] public section
namespace Pivot
open Detour Line

namespace Ring
variable {k : Nat}

theorem two_layer {S : State k → Prop} {A : Nat → Prop} {a b : Nat}
    {x y : State k} (labels : ∀ d, A d ↔ d = a ∨ d = b) (ne : a ≠ b)
    (h : Hamilton (fun z : State k × Bool => S z.1) (StripAdj Flip) (x,false) (y,false)) :
    Hamilton (Layer S A) Flip (addFirst a x) (addFirst a y) := by
  let f : Bool → Nat := fun i => if i then b else a
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j
    cases i <;> cases j <;> simp [f,ne,Ne.symm ne]
  have lift : Hamilton (fun z : State k × Nat => S z.1 ∧ A z.2)
      (StripAdj Flip) (x,a) (y,a) := by
    apply h.map (fun z => (z.1,f z.2))
    · intro i _ j _ e
      have q := Prod.mk.inj e
      exact Prod.ext q.1 (inj _ _ q.2)
    · rintro i _ j _ (⟨p,q⟩ | ⟨p,q⟩)
      · exact .inl ⟨p,congrArg f q⟩
      · exact .inr ⟨p,fun e => q (inj _ _ e)⟩
    · rintro ⟨z,d⟩
      constructor
      · rintro ⟨hz,m⟩
        rcases (labels d).mp m with rfl | rfl
        · exact ⟨(z,false),hz,rfl⟩
        · exact ⟨(z,true),hz,rfl⟩
      · rintro ⟨⟨w,i⟩,hw,eq⟩
        have ed : f i = d := congrArg Prod.snd eq
        have ew : w = z := congrArg Prod.fst eq
        subst w; subst d
        exact ⟨hw,(labels _).mpr (by cases i <;> simp [f])⟩
  exact lay_path lift

variable (P : Ring k)

/-- If the row graph contains an even-distance edge, two or more
exit labels at the first position allow equal prescribed end letters. -/
theorem return_exits {S : State k → Prop} {x y : State k} (h : Hamilton S Flip x y)
    (odd : OddEdge S Flip) {b : Nat} (hb : P.ExtraFirst b) :
    Hamilton (P.Other S) Flip (addFirst P.a x) (addFirst P.a y) := by
  by_cases two : ∀ d, Exit P.G 0 d → d = P.a ∨ d = b
  · have eq : ∀ d, Exit P.G 0 d ↔ d = P.a ∨ d = b := by
      intro d
      refine ⟨two d,?_⟩
      rintro (rfl | rfl)
      · exact P.exit_a
      · exact hb.2
    exact two_layer eq (Ne.symm hb.1) (h.doubleCorrect Flip.symm odd false false)
  obtain ⟨X,mem⟩ := P.exits_list
  have many : Stripes.Many X := by
    apply Classical.byContradiction
    intro few
    apply two
    intro d hd
    by_cases a : d = P.a
    · exact .inl a
    by_cases db : d = b
    · exact .inr db
    exact (few ⟨d,b,P.a,(mem _).mpr hd,(mem _).mpr hb.2,(mem _).mpr P.exit_a,db,a,hb.1⟩).elim
  have ne : x ≠ y := by
    intro e
    subst y
    obtain ⟨i,j,hi,hj,n,_⟩ := odd (fun _ => true)
    exact n ((h.sole _ hi).trans (h.sole _ hj).symm)
  have ha := (mem _).mpr P.exit_a
  exact lay_path ((h.strip X ha ha many ne).congr (fun z => and_congr_right (fun _ => mem _)))

theorem exits_row {S : State k → Prop} {u : State k} (one : ∀ v, S v ↔ v = u)
    {a b : Nat} (ha : Exit P.G 0 a) (hb : Exit P.G 0 b) (ne : a ≠ b) :
    Hamilton (P.Other S) Flip (addFirst a u) (addFirst b u) := by
  obtain ⟨X,mem⟩ := P.exits_list
  have t := (clique X ((mem _).mpr ha) ((mem _).mpr hb) ne).atPosition u Flip
  exact lay_path (t.congr (fun z => and_congr (one _).symm (mem _)))

/-- Every displayed triangle is entirely outside the deleted final box.
The two designated left steps at distinct positions are essential. -/
theorem rest_triangle {e : Nat} (he : P.LastExit e) : OddEdge P.Rest Flip := by
  have hk := P.size
  let j := P.last
  let u : Fin k := ⟨0,by omega⟩
  let c := P.R j
  let x := Chain.set P.L j c
  let y := Chain.set P.L j e
  have uj : u ≠ j := by
    have hj : j.val + 1 = k := lastPos_spec (n := k) (by omega)
    intro eq
    have hv : u.val = 0 := rfl
    omega
  obtain ⟨me,le,re,ce⟩ := P.terminal_copy he
  have terminal : P.B.head j c = none :=
    (P.B_right j).2.trans (by
      have hj : j.val + 1 = k := lastPos_spec (n := k) (by omega)
      simp [rightHead,hj])
  have per : ∀ a, a ∈ P.B.labels j → P.B.head j a = none → P.Rest (Chain.set P.L j a) := by
    intro a ma ea
    have safe : Escapes (P.B.parent (Chain.set P.L j a)) j :=
      .exit (by simp [Net.parent,ea])
    have agree : ∀ i, i ≠ j → P.B.parent P.L i = P.B.parent (Chain.set P.L j a) i :=
      fun i hi => by simp [Net.parent,Chain.set_other _ hi]
    refine ⟨⟨?_,fun i => Escapes.reroute agree safe (P.base.valid_left.2 i)⟩,?_⟩
    · intro i
      by_cases h : i = j
      · subst i; rw [Chain.set_self]; exact ma
      · rw [Chain.set_other _ h]; exact (P.B_left _).1
    · intro box
      have good := (P.final_iff.mp box u).2
      rw [Chain.set_other _ uj] at good
      exact P.box.no u good
  have l : P.Rest P.L := ⟨P.base.valid_left,fun box =>
    P.box.no u (P.final_iff.mp box u).2⟩
  have hx : P.Rest x := per _ (P.B_right _).1 terminal
  have hy : P.Rest y := per _ me (ce.symm.trans terminal)
  have lx : Flip P.L x := ⟨j,by
    rw [show x j = c from Chain.set_self _ _ _]
    exact P.base.diff _,fun _ h => (Chain.set_other _ h _).symm⟩
  have ly : Flip P.L y := ⟨j,by
    rw [show y j = e from Chain.set_self _ _ _]
    exact Ne.symm le,fun _ h => (Chain.set_other _ h _).symm⟩
  have xy : Flip x y := ⟨j,by
    rw [show x j = c from Chain.set_self _ _ _,show y j = e from Chain.set_self _ _ _]
    exact Ne.symm re,fun _ h => (Chain.set_other _ h _).trans (Chain.set_other _ h _).symm⟩
  exact OddEdge.ofTriangle l hx hy lx.ne xy.ne ly.ne lx xy ly

/-- If there is just one green vertex in the base then the closing
face too is a singleton. The parity correction takes place before it. -/
theorem singleton_green (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    (wide : ¬ Binary P.G P.l P.c 0)
    {w x z : State k} (pre : Hamilton P.Rest Flip P.L w) (wx : Flip w x)
    (green : Hamilton P.Green Flip x x) (xz : Flip x z) (blue : Hamilton P.Blue Flip z P.R)
    {b : Nat} (hb : P.ExtraFirst b) :
    P.MarkedOrder P.LastExit P.l P.E := by
  have he := green.ends.1.2
  have simple := (P.green_single (green.sole) he).2
  have br : z = P.R := P.blue_single simple blue.ends.1
  subst z
  have blue1 : ∀ y, P.Blue y ↔ y = P.R :=
    fun y => ⟨P.blue_single simple,fun e => e.symm ▸ P.right_blue⟩
  have l := P.return_exits pre (P.rest_triangle he) hb
  have r := P.exits_row blue1 hb.2 P.exit_a hb.1
  rw [P.left_eq] at l
  rw [P.break_eq] at r
  exact P.join_layers nj ni l wx (P.return_green green wide P.left_usable
    (P.exits_usable hb.2) (Ne.symm hb.1)) xz r

/-- All configurations with exits at both ends and no forward jump,
except the explicitly reserved F case. At least one horizontal edge
is retained in every active right clique. -/
theorem no_jump (h : H k) (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    (wide : ¬ Binary P.G P.l P.c 0) {e : Nat} (he : P.LastExit e)
    (notF : ¬ P.TypeF e) : P.MarkedOrder P.LastExit P.l P.E := by
  obtain ⟨w,x,y,z,r,wx,g,yz,b⟩ := P.three_parts h he
  by_cases same : x = y
  · subst y
    obtain ⟨unique,simple⟩ := P.green_single g.sole he
    have extra : ∃ d, P.ExtraFirst d := by
      apply Classical.byContradiction
      intro none
      exact notF ⟨he,unique,fun d hd => Classical.byContradiction
        (fun ne => none ⟨d,ne,hd⟩),ni,nj,simple⟩
    obtain ⟨d,hd⟩ := extra
    exact P.singleton_green nj ni wide r wx g yz b hd
  · exact P.separated_green nj ni wide r wx g yz b same

end Ring
namespace Chain
variable {n : Nat} (C : Chain n)

theorem triangle (notBare : ¬ C.Bare) : OddEdge C.Valid Flip := by
  have extra : ∃ i a, a ∈ C.labels i ∧ a ≠ C.left i ∧ a ≠ C.right i ∧
      C.head i a ≠ some i := by
    apply Classical.byContradiction
    intro none
    apply notBare
    intro i a ma
    by_cases h : a = C.left i
    · exact .inl h
    by_cases g : a = C.right i
    · exact .inr (.inl g)
    exact .inr (.inr (Classical.byContradiction (fun f => none ⟨i,a,ma,h,g,f⟩)))
  obtain ⟨i,a,m,al,ar,loop⟩ := extra
  let x := C.cut (i.val+1)
  let y := C.cut i.val
  let z := set y i a
  have hy : C.Valid y := C.cut_valid _
  have xi : x i = C.left i := by simp [x,cut]
  have yi : y i = C.right i := by simp [y,cut]
  have zi : z i = a := set_self _ _ _
  have equal : ∀ j, j ≠ i → C.parent y j = C.parent z j :=
    fun j hj => by simp [z,parent,set_other _ hj]
  have safe : ∀ j, j ≠ i → C.parent y j ≠ some i := by
    intro j hj
    change C.parent (C.cut _) j ≠ _
    rw [C.cut_parent]
    by_cases h : j.val < i.val
    · rw [ite_eq_left h]
      unfold leftHead
      split
      · intro e
        have := congrArg Fin.val (Option.some.inj e)
        simp only at this
        omega
      · exact nofun
    · rw [ite_eq_right h]
      unfold rightHead
      split
      · intro e
        have := congrArg Fin.val (Option.some.inj e)
        simp only at this
        omega
      · exact nofun
  have other : ∀ j, Escapes (C.parent y) j → j ≠ i → Escapes (C.parent z) j := by
    intro j hj
    induction hj with
    | @exit u e =>
      intro ne; exact .exit ((equal u ne).symm.trans e)
    | @step u v e _ ih =>
      intro ne
      exact .step ((equal u ne).symm.trans e) (ih (fun h => safe u ne (by rw [e,h])))
  have hz : C.Valid z := by
    constructor
    · intro j
      by_cases h : j = i
      · subst j; rw [zi]; exact m
      · rw [show z j = y j from set_other _ h _]; exact hy.1 j
    · intro j
      by_cases h : j = i
      · subst j
        cases e : C.head i a with
        | none => exact .exit (by rw [parent,zi,e])
        | some j =>
          exact .step (j := j) (by rw [parent,zi,e])
            (other j (hy.2 _) (fun eq => loop (by rw [e,eq])))
      · exact other j (hy.2 _) h
  have s : Flip x y := C.flip_cut i.val i.isLt
  have f : Flip y z := ⟨i,by rw [yi,zi]; exact Ne.symm ar,fun j h => (set_other _ h _).symm⟩
  have g : Flip x z := ⟨i,by rw [xi,zi]; exact Ne.symm al,fun j h => by
    rw [show z j = y j from set_other _ h _]
    by_cases e : j.val < i.val
    · simp [x,y,cut,e,show j.val < i.val+1 by omega]
    · simp [x,y,cut,e,show ¬ j.val < i.val+1 by omega]⟩
  exact OddEdge.ofTriangle (C.cut_valid _) hy hz s.ne f.ne g.ne s f g

@[simp] theorem cuts_length (f : Nat) : (C.cuts f).length = f+1 := by
  induction f with
  | zero => simp [cuts]
  | succ f ih => simp [cuts,ih]

theorem bare_listing (hb : C.Bare) :
    ∃ xs, xs.Nodup ∧ (∀ x, x ∈ xs ↔ C.Valid x) ∧ Steps Flip xs ∧
    xs.head? = some C.left ∧ xs.getLast? = some C.right ∧ xs.length = n+1 := by
  refine ⟨C.cuts n,C.cuts_nodup _ (Nat.le_refl _),?_,C.cuts_steps _ (Nat.le_refl _),
    by simp,C.cuts_last _,C.cuts_length _⟩
  intro x
  rw [C.mem_cuts]
  constructor
  · rintro ⟨t,_,rfl⟩; exact C.cut_valid t
  · intro hx
    apply C.baseline_eq_cut
    exact ⟨hx,fun i => (hb i _ (hx.1 i)).imp_right
      (fun h => h.resolve_right (C.cannot_loop hx i))⟩

end Chain

theorem alternating_ends {A : Type} {x y : A} {xs : List A} (c : A → Bool)
    (hc : Steps (fun i j => c i ≠ c j) xs) (hd : xs.head? = some x)
    (tl : xs.getLast? = some y) :
    c x = if xs.length % 2 = 0 then !(c y) else c y := by
  induction xs generalizing x with
  | nil => contradiction
  | cons a xs ih =>
    have e : a = x := Option.some.inj hd
    subst x
    cases xs with
    | nil => have e : a = y := Option.some.inj tl
             subst y; rfl
    | cons b bs =>
      have t := ih hc.2 (x := b) rfl (by simpa using tl)
      rw [Bool.eq_not_of_ne hc.1,t]
      simp only [List.length_cons]
      by_cases even : (bs.length+1)%2 = 0
      · simp [even, show (bs.length+1+1)%2 ≠ 0 by omega]
      · simp [even, show (bs.length+1+1)%2 = 0 by omega]

theorem even_ladder {A : Type} {S : A → Prop} {R : A → A → Prop} {x y : A} {xs : List A}
    (nd : xs.Nodup) (mem : ∀ i, i ∈ xs ↔ S i) (step : Steps R xs)
    (hd : xs.head? = some x) (tl : xs.getLast? = some y)
    (even : xs.length % 2 = 0) :
    Hamilton (fun z : A × Bool => S z.1) (StripAdj R) (x,false) (y,false) := by
  obtain ⟨c,cy,hc⟩ := alternateColor nd tl true
  have eq := alternating_ends c hc hd tl
  have path := ladderSnake nd step hd tl c hc
  rw [eq,ite_eq_left even,cy] at path
  exact path.congr (fun z => mem _)

namespace Ring
variable {k : Nat} (P : Ring k)

theorem exits_only (h : onlyFirst P.G) (x : State (k+1)) :
    P.Other P.B.Valid x ↔ P.G.Valid x := by
  constructor
  · rintro ⟨hx,e⟩
    have eq := (first_valid P.G e (x ∘ Fin.succ)).mpr hx
    rwa [addFirst_eta] at eq
  · intro hx
    exact ⟨((first_head_eq P.G (a := x 0) (x ∘ Fin.succ)).mp
      (by rwa [addFirst_eta])).1,P.exit_of_only h hx⟩

theorem only_first (h : H k) (only : onlyFirst P.G) (notA : ∀ b, ¬ P.TypeA b) :
    Hamilton P.G.Valid Flip P.l P.E := by
  have main : Hamilton P.B.Valid Flip P.L P.R := h P.base
  by_cases extra : ∃ b, P.ExtraFirst b
  · obtain ⟨b,hb⟩ := extra
    have hp : Hamilton (P.Other P.B.Valid) Flip (addFirst P.a P.L) (addFirst P.a P.R) := by
      by_cases bare : P.base.Bare
      · by_cases two : ∀ d, Exit P.G 0 d → d = P.a ∨ d = b
        · have even : k%2 ≠ 0 := fun odd => notA b ⟨hb,two,only,bare,odd⟩
          have labels : ∀ d, Exit P.G 0 d ↔ d = P.a ∨ d = b := by
            intro d; refine ⟨two d,?_⟩
            rintro (rfl | rfl)
            · exact P.exit_a
            · exact hb.2
          obtain ⟨xs,n,m,s,hd,tl,len⟩ := P.base.bare_listing bare
          exact two_layer labels (Ne.symm hb.1) (even_ladder n m s hd tl (by omega))
        · obtain ⟨X,mem⟩ := P.exits_list
          have many : Stripes.Many X := by
            apply Classical.byContradiction
            intro few
            apply two
            intro d hd
            apply Classical.byContradiction
            intro n
            exact few ⟨d,b,P.a,(mem _).mpr hd,(mem _).mpr hb.2,(mem _).mpr P.exit_a,
              fun e => n (.inr e),fun e => n (.inl e),hb.1⟩
          have ma := (mem _).mpr P.exit_a
          exact lay_path ((main.strip X ma ma many P.ports_ne).congr
            (fun z => and_congr_right (fun _ => mem _)))
      · exact P.return_exits main (P.base.triangle bare) hb
    rw [P.left_eq,P.break_eq] at hp
    exact hp.congr (P.exits_only only)
  · have hp := P.sheet_path h P.exit_a
    rw [P.left_eq,P.break_eq] at hp
    apply hp.congr
    intro x
    exact ⟨And.left,fun hx => ⟨hx,Classical.byContradiction
      (fun n => extra ⟨x 0,n,P.exit_of_only only hx⟩)⟩⟩

end Ring
end Pivot
