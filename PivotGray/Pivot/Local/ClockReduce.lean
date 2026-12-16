module
public import Pivot.Local.ClockFrame
public import Pivot.Chain.Free

/-!
# Suppression and restoration in a clockwise line

A shared endpoint label may be expanded if the projected path visits
a row avoiding it. The latter row separates the initial and final runs;
the expansions on its two sides are independent. We then keep just one
extra first label whenever it is needed.

In §8 the paper retains all exterior labels. Here duplicates may be
suppressed even in the exterior, before ordering its rows. We use
only the order in the reduced instance; `liftTrim` restores a label
in the complete listing, without a claim that row counts agree.
-/

@[expose] public section
namespace Pivot

namespace Fibre
variable {V W : Type} {S : V → Prop} {R : V → V → Prop} {Q : W → W → Prop}
    {F : V → W → Prop}

theorem Expansion.restrict (e : Expansion S R F Q) {T : V → Prop}
    (sub : ∀ x, T x → S x) : Expansion T R F Q :=
  ⟨fun _ hi _ hj => e.unique _ (sub _ hi) _ (sub _ hj),
   fun _ hi => e.row _ (sub _ hi),
   fun _ hi _ hj => e.next _ (sub _ hi) _ (sub _ hj)⟩

theorem Expansion.through (e : Expansion S R F Q) {a b w : V} {x y t : W}
    (h : Hamilton S R a b) (rs : ∀ {i j}, R i j → R j i)
    (qs : ∀ {u v}, Q u v → Q v u) (hx : F a x) (hy : F b y)
    (hw : S w) (one : ∀ z, F w z → z = t) :
    Hamilton (fun z => ∃ i, S i ∧ F i z) Q x y := by
  by_cases aw : a = w
  · subst w
    exact e.ends h rs qs hx hy (.inl (fun z hz => (one z hz).trans (one _ hx).symm))
  obtain ⟨p,L,U,l,r,ds,em,edge⟩ := h.cutBefore hw aw
  have ls : ∀ x, L x → S x := fun x hl => (em _).mp (.inl hl)
  have us : ∀ x, U x → S x := fun x hu => (em _).mp (.inr hu)
  obtain ⟨c,hc,pre⟩ := (e.restrict ls).lift l hx
  obtain ⟨d,hd,post⟩ := (e.restrict us).lift (r.rev rs) hy
  obtain ⟨d',hd',link⟩ := e.next _ (ls _ l.ends.2) _ hw edge c hc
  have de : d' = d := (one _ hd').trans (one _ hd).symm
  subst d'
  refine (pre.join (post.rev qs) ?_ link).congr ?_
  · rintro z ⟨i,hi,hiz⟩ ⟨j,hj,hjz⟩
    have ij := e.unique i (ls _ hi) j (us _ hj) z hiz hjz
    exact ds _ hi (ij.symm ▸ hj)
  · intro z
    constructor
    · rintro (⟨i,hi,hiz⟩ | ⟨j,hj,hjz⟩)
      · exact ⟨i,ls _ hi,hiz⟩
      · exact ⟨j,us _ hj,hjz⟩
    · rintro ⟨i,hi,hiz⟩
      exact ((em i).mpr hi).elim (fun l => .inl ⟨i,l,hiz⟩) (fun r => .inr ⟨i,r,hiz⟩)

end Fibre

namespace Line
open Chain
variable {n : Nat} (G : Line n)

theorem valid_alias {p : State n} (hp : G.Valid p) {i : Fin n} {b : Nat}
    (hb : b ∈ G.labels i) (he : G.head i b = G.head i (p i)) :
    G.Valid (set p i b) := by
  have eq : G.parent (set p i b) = G.parent p := by
    funext j
    by_cases ji : j = i
    · subst j; simpa [Net.parent] using he
    · simp [Net.parent,set_other _ ji]
  refine ⟨fun j => ?_,by rw [eq]; exact hp.2⟩
  by_cases ji : j = i
  · subst j; simpa
  · rw [set_other _ ji]; exact hp.1 j

theorem restoreBetween {i : Fin n} {a b : Nat} {l r : State n}
    (ha : a ∈ G.labels i) (hb : b ∈ G.labels i) (ab : a ≠ b)
    (eq : G.head i a = G.head i b)
    (path : Hamilton (exclude G i b).Valid Flip l r)
    (avoid : ∃ w, (exclude G i b).Valid w ∧ w i ≠ a) :
    Hamilton G.Valid Flip l r := by
  have exp := copy_expansion (i := i) (b := b) (S := (exclude G i b).Valid)
    (fun p hp => ((exclude_valid G i b p).mp hp).2) a
  obtain ⟨w,hw,wa⟩ := avoid
  have lift := exp.through (w := w) (t := w) path Flip.symm Flip.symm (.inl rfl) (.inl rfl)
    hw (fun z hz => by simpa [copies,wa] using hz)
  apply lift.congr
  intro z
  constructor
  · rintro ⟨p,hp,hz⟩
    have pv := ((exclude_valid _ _ _ _).mp hp).1
    rcases hz with rfl | ⟨e,rfl⟩
    · exact pv
    · exact valid_alias G pv hb (by rw [e,eq])
  · intro hv
    by_cases zb : z i = b
    · have va := valid_alias G hv ha (by rw [zb,eq])
      exact ⟨set z i a,(exclude_valid _ _ _ _).mpr ⟨va,by simp [ab]⟩,
        .inr ⟨set_self _ _ _,by rw [← zb]; exact (set_twice z i a).symm⟩⟩
    · exact ⟨z,(exclude_valid _ _ _ _).mpr ⟨hv,zb⟩,.inl rfl⟩

end Line

open Line
namespace ClockFrame
variable {k m : Nat} (P : ClockFrame k m)

def root (_P : ClockFrame k m) : Fin (k+1+m) := ⟨0,by omega⟩
def knot (_P : ClockFrame k m) : Fin (k+1+m) := (Fin.last k).castAdd m

def usable (w : Nat) : Prop :=
  w ∈ P.G.labels P.root ∧ P.G.head P.root w ≠ some P.root ∧
    w ≠ P.l P.root ∧ w ≠ P.c P.root

def long (w : Nat) : Prop :=
  w ∈ P.G.labels P.root ∧ ∃ j, 1 < j.val ∧ P.G.head P.root w = some j

def chosen (w : Nat) : Prop :=
  (¬ HasJump P.G ∧ w = P.l P.root) ∨
    (P.usable w ∧ ((∃ z, P.long z) → P.long w))

def keep (w : Nat) (i : Fin (k+1+m)) (b : Nat) : Prop :=
  b = P.l i ∨ b = P.c i ∨ (i = P.knot ∧ b = P.e) ∨ (i = P.root ∧ b = w)

def Slim (w : Nat) : Prop :=
  ∀ (i : Fin (k+1+m)) a b, a ∈ P.G.labels i → b ∈ P.G.labels i → a ≠ b →
    P.G.head i a = P.G.head i b → P.keep w i b

theorem knot_pos : 0 < P.knot.val := P.hk
theorem root_val : P.root.val = 0 := rfl
theorem knot_val : P.knot.val = k := rfl
theorem knot_ne : P.knot ≠ P.root := by
  intro e
  exact Nat.ne_of_gt P.hk (congrArg Fin.val e)

theorem c_mem (i : Fin (k+1+m)) : P.c i ∈ P.G.labels i := by
  by_cases hi : i.val+1 < k+1+m
  · exact (P.forward _ hi).1
  · exact (P.closing _ (by omega)).1

theorem c_nonexit (i : Fin (k+1+m)) : P.G.head i (P.c i) ≠ none := by
  by_cases hi : i.val+1 < k+1+m
  · rw [(P.forward _ hi).2]; simp [rightHead,hi]
  · rw [(P.closing i (by omega)).2]; simp

theorem l_nonexit (i : Fin (k+1+m)) (ne : i ≠ P.root) : P.G.head i (P.l i) ≠ none := by
  have ip : 0 < i.val := by
    have e : i.val ≠ 0 := fun h => ne (Fin.ext h)
    omega
  rw [(P.left _).2]; simp [leftHead,ip]

theorem lr_head (i : Fin (k+1+m)) : P.G.head i (P.l i) ≠ P.G.head i (P.c i) := by
  have hk := P.hk
  have hm := P.hm
  rw [(P.left _).2]
  by_cases hi : i.val+1 < k+1+m
  · rw [(P.forward _ hi).2]
    exact left_right_ne (by omega)
  · rw [(P.closing i (by omega)).2]
    simp [leftHead,show 0 < i.val by omega,Fin.ext_iff]; omega

theorem straight_root : P.G.head P.root (P.c P.root) = some ⟨1,by have := P.hk; omega⟩ := by
  have hk := P.hk
  have h : P.root.val + 1 < k+1+m := by rw [P.root_val]; omega
  rw [(P.forward _ h).2]
  simp [rightHead,root]; omega

theorem left_root : P.G.head P.root (P.l P.root) = none := (P.left P.root).2

theorem long_usable (w : Nat) (hw : P.long w) : P.usable w := by
  obtain ⟨mem,j,hj,he⟩ := hw
  refine ⟨mem,?_,?_,?_⟩
  · intro e; rw [he] at e
    have eq : j = P.root := Option.some.inj e
    rw [eq,P.root_val] at hj; omega
  · rintro rfl; rw [P.left_root] at he; contradiction
  · rintro rfl; rw [P.straight_root] at he
    have e := congrArg Fin.val (Option.some.inj he)
    simp only at e; omega

theorem choose : ∃ w, P.chosen w := by
  by_cases jump : HasJump P.G
  · by_cases first : ∃ z, P.long z
    · obtain ⟨w,hw⟩ := first
      exact ⟨w,.inr ⟨P.long_usable w hw,fun _ => hw⟩⟩
    have extra := P.extra.resolve_right (fun h => h jump)
    suffices ∃ w, P.usable w by
      obtain ⟨w,hw⟩ := this
      exact ⟨w,.inr ⟨hw,fun e => (first e).elim⟩⟩
    apply Classical.byContradiction
    intro bad
    apply extra
    intro w hw
    by_cases e : P.G.head P.root w = some P.root
    · exact .inl e
    by_cases l : w = P.l P.root
    · exact .inr (.inl l)
    by_cases c : w = P.c P.root
    · exact .inr (.inr c)
    exact (bad ⟨w,hw,e,l,c⟩).elim
  exact ⟨_,.inl ⟨jump,rfl⟩⟩

theorem noAlias {w : Nat} (thin : P.Slim w) {i : Fin (k+1+m)} (ne : i ≠ P.root)
    {a b : Nat} (ha : a ∈ P.G.labels i) (hb : b ∈ P.G.labels i)
    (eq : P.G.head i a = P.G.head i b) : a = b := by
  by_cases e : a = b
  · exact e
  have kept : ∀ z, P.keep w i z → z = P.l i ∨ z = P.c i ∨ P.G.head i z = none := by
    rintro z (h|h|⟨rfl,rfl⟩|⟨rfl,_⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr P.exit.2)
    · contradiction
  have ka := kept _ (thin i b a hb ha (Ne.symm e) eq.symm)
  have kb := kept _ (thin i a b ha hb e eq)
  have l := P.l_nonexit i ne
  have c := P.c_nonexit i
  have d := P.lr_head i
  rcases ka with rfl|rfl|aa <;> rcases kb with rfl|rfl|bb <;> try grind
  have ka' := thin i b a hb ha (Ne.symm e) eq.symm
  have kb' := thin i a b ha hb e eq
  unfold keep at *
  grind

theorem hasOther (h : ∀ j, j ≤ k+1+m → H j) :
    ∃ v, P.G.Valid v ∧ v P.root ≠ P.l P.root := by
  have hx := (P.ext (h _ (by omega))).ends.1
  have hr := (P.prefixPath (h _ (by omega)) P.X).ends.2
  refine ⟨P.D.paste P.R P.X,(P.G.pasted_valid P.D _ _).mpr ⟨hx,hr⟩,?_⟩
  change P.D.paste P.R P.X (P.D.lo 0) ≠ P.l P.root
  rw [P.D.paste_lo]
  have hk := P.hk
  have eq : P.R 0 = P.c P.root := by simp [R,turn,Nat.ne_of_gt hk]; rfl
  rw [eq]
  exact Ne.symm (P.diff _)

variable {w b : Nat} {i : Fin (k+1+m)}

theorem kept_mem (remove : ¬ P.keep w i b) (j : Fin (k+1+m)) {a : Nat}
    (mem : a ∈ P.G.labels j) (ha : P.keep w j a) :
    a ∈ (exclude P.G i b).labels j := by
  refine (exclude_mem _ _ _ _ _).mpr ⟨mem,?_⟩
  rintro rfl rfl
  exact remove ha

theorem trimExtra (ch : P.chosen w) (remove : ¬ P.keep w i b) :
    ¬ Binary (exclude P.G i b) P.l P.c P.root ∨ ¬ HasJump (exclude P.G i b) := by
  rcases ch with ⟨nj,_⟩ | ⟨⟨hw,nw,lw,cw⟩,_⟩
  · right
    rintro ⟨s,t,st,a,ha,eq⟩
    exact nj ⟨s,t,st,a,((exclude_mem _ _ _ _ _).mp ha).1,eq⟩
  · left
    intro binary
    have m := P.kept_mem remove P.root hw (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    exact (binary _ m).elim nw (fun e => e.elim lw cw)

def trim (ch : P.chosen w) (remove : ¬ P.keep w i b) : ClockFrame k m where
  G := exclude P.G i b
  l := P.l
  c := P.c
  e := P.e
  hk := P.hk
  hm := P.hm
  left j := ⟨P.kept_mem remove _ (P.left j).1 (.inl rfl),(P.left j).2⟩
  forward j hj := ⟨P.kept_mem remove _ (P.c_mem j) (.inr (.inl rfl)),(P.forward j hj).2⟩
  closing j hj := ⟨P.kept_mem remove _ (P.c_mem j) (.inr (.inl rfl)),(P.closing j hj).2⟩
  diff := P.diff
  exit := ⟨P.kept_mem remove _ P.exit.1 (.inr (.inr (.inl ⟨rfl,rfl⟩))),P.exit.2⟩
  final _ _ he := P.final _ _ ⟨((exclude_mem _ _ _ _ _).mp he.1).1,he.2⟩
  extra := P.trimExtra ch remove

theorem trimChosen (ch : P.chosen w) (remove : ¬ P.keep w i b) :
    (P.trim ch remove).chosen w := by
  rcases ch with ⟨nj,e⟩|⟨⟨hw,ne,lw,cw⟩,jw⟩
  · refine .inl ⟨?_,e⟩
    rintro ⟨s,t,st,a,ha,eq⟩
    exact nj ⟨s,t,st,a,((exclude_mem _ _ _ _ _).mp ha).1,eq⟩
  · have mw := P.kept_mem remove P.root hw (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    refine .inr ⟨⟨mw,ne,lw,cw⟩,?_⟩
    rintro ⟨z,hz,eq⟩
    exact ⟨mw,(jw ⟨z,((exclude_mem _ _ _ _ _).mp hz).1,eq⟩).2⟩

theorem trimSimple (ch : P.chosen w) (remove : ¬ P.keep w i b) (simple : P.SimpleLast) :
    (P.trim ch remove).SimpleLast := by
  constructor
  · rintro ⟨t,tp,lt,a,mem,eq⟩
    exact simple.1 ⟨t,tp,lt,a,((exclude_mem P.G i b (P.D.lo t) a).mp mem).1,eq⟩
  · rintro ⟨s,t,st,a,ma,eq⟩
    exact simple.2 ⟨s,t,st,a,((exclude_mem P.G i b (P.D.lo s) a).mp ma).1,eq⟩

theorem liftTrim (h : ∀ j, j ≤ k+1+m → H j) (ch : P.chosen w)
    (remove : ¬ P.keep w i b) {a : Nat}
    (ha : a ∈ P.G.labels i) (hb : b ∈ P.G.labels i) (ab : a ≠ b)
    (eq : P.G.head i a = P.G.head i b) (done : (P.trim ch remove).Goal) : P.Goal := by
  have path : Hamilton (exclude P.G i b).Valid Flip P.l (firstBreak P.l P.c) := done
  apply restoreBetween P.G ha hb ab eq path
  by_cases la : P.l i = a
  · by_cases zero : i = P.root
    · subst i
      obtain ⟨v,hv,ne⟩ := (P.trim ch remove).hasOther h
      exact ⟨v,hv,la ▸ ne⟩
    have ip : i.val ≠ 0 := fun e => zero (Fin.ext e)
    exact ⟨_,path.ends.2,by simp [firstBreak,ip,← la,Ne.symm (P.diff i)]⟩
  exact ⟨_,path.ends.1,la⟩

/-- It is enough to prove the remaining assertion on frames with
pairwise distinct heads except for the chosen first label. -/
theorem reduce (h : ∀ j, j ≤ k+1+m → H j)
    (solve : ∀ (Q : ClockFrame k m) (w : Nat), Q.SimpleLast → Q.chosen w → Q.Slim w → Q.Goal)
    (simple : P.SimpleLast) : P.Goal := by
  obtain ⟨w,ch⟩ := P.choose
  suffices ∀ n : Nat, ∀ pairs : List (Fin (k+1+m) × Nat), pairs.length ≤ n →
      (∀ j a, a ∈ P.G.labels j → (j,a) ∈ pairs) → P.Goal by
    let pairs := (List.finRange (k+1+m)).flatMap fun j => (P.G.labels j).map fun a => (j,a)
    apply this pairs.length pairs (Nat.le_refl _)
    intro j a ha
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  intro n
  induction n generalizing P with
  | zero =>
    intro pairs len cover
    have := List.length_pos_of_mem (cover P.root _ (P.left _).1)
    omega
  | succ n ih =>
    intro pairs len cover
    by_cases bad : ∃ i a b, a ∈ P.G.labels i ∧ b ∈ P.G.labels i ∧
        a ≠ b ∧ P.G.head i a = P.G.head i b ∧ ¬ P.keep w i b
    · obtain ⟨i,a,b,ha,hb,ab,eq,remove⟩ := bad
      apply P.liftTrim h ch remove ha hb ab eq
      apply ih (P.trim ch remove) (P.trimSimple ch remove simple)
        (P.trimChosen ch remove) (pairs.erase (i,b))
      · rw [List.length_erase_of_mem (cover i b hb)]; omega
      · intro j z hz
        obtain ⟨mem,ne⟩ := (exclude_mem P.G i b j z).mp hz
        have d : (j,z) ≠ (i,b) := by
          intro e; cases e; exact ne rfl rfl
        exact (List.mem_erase_of_ne d).mpr (cover _ _ mem)
    · apply solve P w simple ch
      intro i a b ha hb ab he
      exact Classical.byContradiction (fun hn => bad ⟨i,a,b,ha,hb,ab,he,hn⟩)

/-- In the two parallel cases there are no other first labels except
loops. An actual first jump in a residual frame must leave the prefix. -/
theorem firstChoices (simple : P.SimpleLast) (ch : P.chosen w) (thin : P.Slim w) :
    (P.long w ∧ ∃ j : Fin m, P.G.head P.root w = some (P.D.hi j)) ∨
    ((∀ a ∈ P.G.labels P.root, P.G.head P.root a ≠ some P.root →
      a = P.l P.root ∨ a = P.c P.root ∨ a = w) ∧
      ((¬ HasJump P.G ∧ w = P.l P.root) ∨
        (P.usable w ∧ (P.G.head P.root w = none ∨
          P.G.head P.root w = P.G.head P.root (P.c P.root))))) := by
  by_cases jump : ∃ z, P.long z
  · have lw : P.long w := by
      rcases ch with ⟨nj,_⟩ | ⟨_,j⟩
      · obtain ⟨z,hz,t,ht,eq⟩ := jump
        exact (nj ⟨P.root,t,ht,z,hz,eq⟩).elim
      exact j jump
    refine .inl ⟨lw,?_⟩
    obtain ⟨hw,t,ht,eq⟩ := lw
    rcases P.D.onto t with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact (P.noJumpInside simple 0 i ht w hw eq).elim
    · exact ⟨j,eq⟩
  have heads : ∀ z ∈ P.G.labels P.root, P.G.head P.root z ≠ some P.root →
      P.G.head P.root z = none ∨ P.G.head P.root z = P.G.head P.root (P.c P.root) := by
    intro z hz ne
    cases e : P.G.head P.root z with
    | none => exact .inl rfl
    | some t =>
      have nz : t.val ≠ 0 := fun a => ne (e.trans (congrArg some (Fin.ext a)))
      have le : ¬ 1 < t.val := fun h => jump ⟨z,hz,t,h,e⟩
      exact .inr (by rw [P.straight_root]; exact congrArg some (Fin.ext (by simp; omega)))
  refine .inr ⟨?_,?_⟩
  · intro a ha ne
    by_cases l : a = P.l P.root
    · exact .inl l
    by_cases c : a = P.c P.root
    · exact .inr (.inl c)
    have keep : P.keep w P.root a := by
      rcases heads a ha ne with e|e
      · exact thin _ _ _ (P.left _).1 ha (Ne.symm l) (P.left_root.trans e.symm)
      · exact thin _ _ _ (P.c_mem _) ha (Ne.symm c) e.symm
    have nk := P.knot_ne
    unfold ClockFrame.keep at keep
    grind
  · rcases ch with no|⟨hu,_⟩
    · exact .inl no
    · exact .inr ⟨hu,heads _ hu.1 hu.2.1⟩

/-- In the absence of exterior exits, no projected head becomes a
genuine exit except through an original genuine exit in the prefix. -/
theorem headNone {y : State m} (hy : P.rows.Valid y) (i : Fin (k+1)) (a : Nat) :
    (P.net y).head i a = none ↔ P.G.head (P.D.lo i) a = none := by
  have trace : ∀ v, P.D.Trace (P.G.fixed P.D y) v none → v = none := by
    intro v e
    generalize hz : (none : Option (Fin (k+1))) = z at e
    induction e with
    | sink => rfl
    | here => contradiction
    | @next j _ _ ih =>
      have eq := ih hz
      have bound := P.final _ _ ⟨hy.1 j,eq⟩
      change k + 1 + j.val ≤ k at bound
      omega
  constructor
  · intro e
    have q := P.D.trace_resolve (P.G.fixed P.D y) hy.2 (P.G.head (P.D.lo i) a)
    change P.D.resolve _ (P.G.head (P.D.lo i) a) = none at e
    rw [e] at q
    exact trace _ q
  · intro e
    change P.D.resolve _ (P.G.head (P.D.lo i) a) = none
    rw [e,Split.resolve_none]

theorem uniqueExit (thin : P.Slim w) {y : State m} (hy : P.rows.Valid y)
    {a : Nat} (ex : Exit (P.net y) (Fin.last k) a) : a = P.e :=
  P.noAlias thin P.knot_ne ex.1 P.exit.1 (((P.headNone hy _ _).mp ex.2).trans P.exit.2.symm)

theorem noInternal (simple : P.SimpleLast) {y : State m} (hy : P.rows.Valid y) :
    ¬ InternalExit (P.net y) := by
  rintro ⟨i,ip,ilt,a,mem,e⟩
  exact P.noEarlier simple i ip (by omega) a ⟨mem,(P.headNone hy _ _).mp e⟩

theorem headInside {y : State m} {i j : Fin (k+1)} {a : Nat}
    (head : P.G.head (P.D.lo i) a = some (P.D.lo j)) :
    (P.net y).head i a = some j := by
  change P.D.resolve _ (P.G.head (P.D.lo i) a) = some j
  rw [head,Split.resolve_lo]

theorem projectedHead {y : State m} {i j : Fin (k+1)} {a : Nat}
    (head : (P.net y).head i a = some j) :
    P.G.head (P.D.lo i) a = some (P.D.lo j) ∨
      ∃ t, P.G.head (P.D.lo i) a = some (P.D.hi t) ∧
        P.G.dest P.D y t = some j := by
  cases e : P.G.head (P.D.lo i) a with
  | none =>
    change P.D.resolve _ (P.G.head (P.D.lo i) a) = some j at head
    rw [e,Split.resolve_none] at head
    contradiction
  | some s =>
    rcases P.D.onto s with ⟨z,rfl⟩ | ⟨t,rfl⟩
    · have hz := P.headInside (y := y) e
      exact .inl (congrArg (fun t => some (P.D.lo t)) (Option.some.inj (hz.symm.trans head)))
    · exact .inr ⟨t,rfl,by
        change P.D.resolve _ (P.G.head (P.D.lo i) a) = some j at head
        rw [e] at head; exact head⟩

theorem destB (t : Fin m) : P.G.dest P.D P.B t = some 0 := by
  exact P.D.resolve_eq _ (final_trace P.G P.forward
    (final_closing P.G P.closing (Nat.zero_lt_succ k)) t)

/-- No parallel choice can imitate a noninitial right step in the
final row. All labels coming from the exterior point to the first
vertex, not to a successor. -/
theorem straightUnique (thin : P.Slim w) (i : Fin (k+1))
    (ip : 0 < i.val) (lt : i.val < k) {a : Nat}
    (mem : a ∈ (P.net P.B).labels i)
    (head : (P.net P.B).head i a = rightHead i) : a = P.C i := by
  have nz : P.D.lo i ≠ P.root := fun eq => (Nat.ne_of_gt ip) (congrArg Fin.val eq)
  let j : Fin (k+1) := ⟨i.val+1,by omega⟩
  have e : (P.net P.B).head i a = some j := by rw [head];simp [rightHead,lt,j]
  rcases P.projectedHead e with h|⟨t,_,ht⟩
  · exact P.noAlias thin nz mem (P.c_mem _) (h.trans
      (((P.forward _ (by change i.val+1 < k+1+m; omega)).2).trans (right_lo i (by omega))).symm)
  · rw [P.destB] at ht
    have z : 0 = j.val := congrArg Fin.val (Option.some.inj ht)
    simp [j] at z

end ClockFrame
end Pivot
