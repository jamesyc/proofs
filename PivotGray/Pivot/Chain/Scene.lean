module
public import Pivot.Chain.Omission
public import Pivot.Chain.Final
public import Pivot.Chain.Host

/-!
# Projection at the last predecessor of the first vertex

In formula (1) of §3.3 the prefix length r is k+1 here, and the
exterior has m positions. A single exterior vertex is allowed. All
ports and all possible first labels are literal labels of the initial line.
-/
@[expose] public section
namespace Pivot
open Line Defects

structure Scene (k m : Nat) where
  C : Chain (k+1+m)
  hk : 2 ≤ k
  hm : 0 < m
  simple : C.Simple
  internal : ¬ InternalExit C.net
  wide : ¬ Binary C.net C.left C.right ((0 : Fin (k+1)).castAdd m)
  jump : Nat
  jump_mem : jump ∈ C.labels ((Fin.last k).castAdd m)
  jump_head : C.head ((Fin.last k).castAdd m) jump = some ((0 : Fin (k+1)).castAdd m)
  maximal : ∀ i : Fin m, ∀ a ∈ C.labels (i.natAdd (k+1)),
    C.head (i.natAdd (k+1)) a ≠ some ((0 : Fin (k+1)).castAdd m)

namespace Scene
variable {k m : Nat} (S : Scene k m)

abbrev D (_ : Scene k m) := interval (k+1) m
def l := S.C.left ∘ S.D.lo
def r := S.C.right ∘ S.D.lo
def c := Chain.set S.r (Fin.last k) S.jump
def first := S.C.left ∘ S.D.hi
def final := S.C.right ∘ S.D.hi
def rows := (S.C.net.exterior S.D).Valid

theorem left : Left S.C.net S.C.left := fun i => ⟨S.C.left_mem i,S.C.head_left i⟩
theorem right : Right S.C.net S.C.right := fun i => ⟨S.C.right_mem i,S.C.head_right i⟩

theorem main (h : H m) : Hamilton S.rows Flip S.first S.final :=
  to_full _ h (ext_left S.C.net S.left) (ext_right S.C.net S.right) (fun _ => S.C.diff _)

theorem before (i : Fin (k+1)) (hi : i.val < k) : S.c i = S.r i :=
  Chain.set_other _ (fun e => by subst i; simp at hi) _

theorem first_step : S.c 0 = S.r 0 := S.before 0 (by simp; have := S.hk; omega)

theorem diff (i : Fin (k+1)) : S.l i ≠ S.c i := by
  by_cases h : i.val < k
  · rw [S.before _ h]
    exact S.C.diff _
  have ei : i = Fin.last k := Fin.ext (show i.val = k by omega)
  subst i
  rw [c,Chain.set_self]
  intro e
  have z := S.jump_head
  change S.C.left ((Fin.last k).castAdd m) = S.jump at e
  rw [← e,S.C.head_left,left_lo] at z
  have hk := S.hk
  simp [leftHead,show 0 < k by omega,Fin.ext_iff] at z
  omega

noncomputable def ring (y : State m) : Ring k where
  G := S.C.net.interior S.D y
  l := S.l
  c := S.c
  size := S.hk
  left := int_left _ S.left y
  forward i hi := by
    rw [S.before i (by omega)]
    exact int_forward _ (fun j _ => S.right j) y i hi
  closing i hi := by
    have e : i = Fin.last k := Fin.ext (show i.val = k by omega)
    subst i
    rw [c,Chain.set_self]
    refine ⟨S.jump_mem,?_⟩
    change S.D.resolve _ (S.C.head ((Fin.last k).castAdd m) S.jump) = _
    rw [S.jump_head]
    exact S.D.resolve_lo _ 0
  diff := S.diff

def pack (y : State m) (x : State (k+1)) := S.D.paste x y
def row (y : State m) (z : State (k+1+m)) :=
  ∃ x, (S.ring y).G.Valid x ∧ S.pack y x = z

def active (κ : Kind) (y : State m) := S.rows y ∧ (S.ring y).Active κ

def block (κ : Kind) (y : State m) (z : State (k+1+m)) :=
  ∃ x, (S.ring y).Block κ x ∧ S.pack y x = z

noncomputable def layout : Layout (State m) (State (k+1+m)) where
  rows := S.rows
  Q := Flip
  R := Flip
  last := S.final
  goal := S.C.right
  row := S.row
  L y := S.pack y S.l
  E y := S.pack y (firstBreak S.l S.c)
  defect y := (S.ring y).kind
  active := S.active
  block := S.block
  left b y := S.pack y (addFirst b (S.ring y).L)
  endpt b y := S.pack y (addFirst b (S.ring y).R)

theorem pack_flip {x z : State (k+1)} (y : State m) (h : Flip x z) :
    Flip (S.pack y x) (S.pack y z) := S.D.flip_lo y h

theorem exterior_flip {y w : State m} (x : State (k+1)) (h : Flip y w) :
    Flip (S.pack y x) (S.pack w x) := S.D.flip_hi x h

theorem child_valid (y : State m) (x : State (k+1)) :
    S.C.Valid (S.pack y x) ↔ S.rows y ∧ (S.ring y).G.Valid x :=
  S.C.net.pasted_valid S.D _ _

theorem pack_first : S.pack S.first S.l = S.C.left := S.D.paste_eta _
theorem pack_final : S.pack S.final S.r = S.C.right := S.D.paste_eta _

/-- An exterior trajectory never reaches the first position before
reaching a different prefix position. -/
theorem avoids_first {y : State m} (hy : S.rows y) (d : Fin m) :
    S.C.net.dest S.D y d ≠ some 0 :=
  S.D.avoids (q := S.C.net.fixed S.D y) hy.2
    (fun i => S.maximal i (y i) (hy.1 i)) d

theorem survives {y : State m} (hy : S.rows y) (b : Nat) :
    (S.ring y).Usable b ↔
      b ∈ S.C.labels (S.D.lo 0) ∧ S.C.head (S.D.lo 0) b ≠ some (S.D.lo 0) := by
  change (_ ∧ S.D.resolve (S.C.net.fixed S.D y) (S.C.head (S.D.lo 0) b) ≠ some 0) ↔ _
  apply and_congr_right
  intro _
  cases e : S.C.head (S.D.lo 0) b with
  | none => simp
  | some i =>
    rcases S.D.onto i with ⟨j,rfl⟩ | ⟨d,rfl⟩
    · rw [S.D.resolve_lo]
      simp only [ne_eq,Option.some.injEq]
      exact not_congr ⟨fun e => congrArg _ e,fun e => S.D.lo_inj e⟩
    · exact iff_of_true (S.avoids_first hy d)
        (fun eq => S.D.disj 0 d (Option.some.inj eq).symm)

theorem usable_iff {x y : State m} (hx : S.rows x) (hy : S.rows y) (b : Nat) :
    (S.ring x).Usable b ↔ (S.ring y).Usable b :=
  (S.survives hx b).trans (S.survives hy b).symm

theorem extra : ∃ b ∈ S.C.labels (S.D.lo 0),
    S.C.head (S.D.lo 0) b ≠ some (S.D.lo 0) ∧ b ≠ S.l 0 ∧ b ≠ S.c 0 := by
  apply Classical.byContradiction
  intro none
  apply S.wide
  intro b hb
  by_cases loop : S.C.head (S.D.lo 0) b = some (S.D.lo 0)
  · exact .inl loop
  by_cases l : b = S.l 0
  · exact .inr (.inl l)
  by_cases r : b = S.c 0
  · rw [S.first_step] at r
    exact .inr (.inr r)
  exact (none ⟨b,hb,loop,l,r⟩).elim

theorem not_binary {y : State m} (hy : S.rows y) :
    ¬ Binary (S.ring y).G S.l S.c 0 := by
  obtain ⟨b,m,n,l,r⟩ := S.extra
  intro h
  have e := (S.survives hy b).mpr ⟨m,n⟩
  exact (h b m).elim e.2 (fun d => d.elim l r)

theorem final_right : Right (S.ring S.final).G S.r :=
  int_right_final _ S.right S.hm

theorem final_exit : (S.ring S.final).LastExit (S.r (Fin.last k)) :=
  ⟨(S.final_right _).1,(S.final_right _).2.trans (by simp [rightHead])⟩

theorem other_head {b : Nat} (hb : b ∈ S.C.labels (S.D.lo 0))
    (bl : b ≠ S.l 0) (br : b ≠ S.c 0) :
    S.C.head (S.D.lo 0) b ≠ none ∧ S.C.head (S.D.lo 0) b ≠ rightHead (S.D.lo 0) := by
  rw [S.first_step] at br
  have h : ¬ (S.C.head (S.D.lo 0) b = leftHead (S.D.lo 0) ∨
      S.C.head (S.D.lo 0) b = rightHead (S.D.lo 0)) :=
    fun eq => (S.simple.designated hb eq).elim bl br
  exact ⟨fun e => h (.inl e),fun e => h (.inr e)⟩

theorem final_regular (last : S.rows S.final) : S.layout.Regular S.final := by
  apply (S.ring _).kind_none.mpr
  rintro (b | e) fault
  · have h := fault.only _ _ S.final_exit
    have hk := S.hk
    simp only [Fin.val_last] at h
    omega
  · obtain ⟨b,mb,notLoop,bl,br⟩ := S.extra
    have survive := (S.survives last b).mpr ⟨mb,notLoop⟩
    obtain ⟨_,nr⟩ := S.other_head mb bl br
    have nh : (S.ring S.final).G.head 0 b ≠ none :=
      fun h => bl (fault.single b ⟨mb,h⟩)
    cases he : S.C.head (S.D.lo 0) b with
    | none =>
      apply nh
      change S.D.resolve _ (S.C.head _ _) = none
      rw [he,Split.resolve_none]
    | some v =>
      rcases S.D.onto v with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · have pe : (S.ring S.final).G.head 0 b = some i := by
          change S.D.resolve _ (S.C.head _ _) = _
          rw [he,Split.resolve_lo]
        have i0 : i ≠ 0 := fun e => survive.2 (by rw [pe,e])
        have i1 : ¬ (0 : Fin (k+1)).val + 1 < i.val :=
          fun lt => fault.no_jump ⟨0,i,lt,b,mb,pe⟩
        have iv : i.val ≠ 0 := fun h => i0 (Fin.ext h)
        have hv : i.val = 1 := by simp only [Fin.val_zero] at i1; omega
        have hk := S.hk
        apply nr
        rw [he]
        exact congrArg some (Fin.ext hv) |>.trans
          (right_lo (m := m) (0 : Fin (k+1)) (by simp; omega)).symm
      · apply nh
        change S.D.resolve _ (S.C.head _ _) = none
        rw [he]
        exact final_dest _ S.right j

theorem entering {i : Fin (k+1)} {b : Nat} {y : State m}
    (hb : Exit (S.ring y).G i b) (orig : S.C.head (S.D.lo i) b ≠ none) :
    ∃ d, S.C.head (S.D.lo i) b = some (S.D.hi d) := by
  cases h : S.C.head (S.D.lo i) b with
  | none => contradiction
  | some v =>
    rcases S.D.onto v with ⟨j,rfl⟩ | ⟨d,rfl⟩
    · have he := hb.2
      change S.D.resolve _ (S.C.head _ _) = none at he
      rw [h,Split.resolve_lo] at he
      contradiction
    · exact ⟨_,rfl⟩

theorem active_head {y : State m} {κ : Kind} (h : S.active κ y) :
    ∃ d, ∀ z, S.active κ z ↔ S.C.net.Active S.D d z := by
  cases κ with
  | A b =>
    have ha : (S.ring y).ExtraFirst b := h.2
    have br : b ≠ S.c 0 := by
      intro eq
      have hx := ha.2.2
      have hk := S.hk
      change b = (S.ring y).c 0 at eq
      rw [eq,((S.ring y).forward 0 (by simp; omega)).2] at hx
      simp [rightHead,show 0 < k by omega] at hx
    obtain ⟨d,ed⟩ := S.entering ha.2 (S.other_head ha.2.1 ha.1 br).1
    refine ⟨d,?_⟩
    intro z
    constructor
    · rintro ⟨hz,_,_,ex⟩
      exact (S.C.net.active_exit S.D hz ed).mp ex
    · intro hz
      exact ⟨hz.1,ha.1,ha.2.1,(S.C.net.active_exit S.D hz.1 ed).mpr hz⟩
  | F e =>
    have ha : (S.ring y).LastExit e := h.2
    have hk := S.hk
    have hm := S.hm
    have no : S.C.head (S.D.lo (Fin.last k)) e ≠ none := by
      intro ex
      exact S.internal ⟨(Fin.last k).castAdd m,by simp; omega,by simp; omega,
        e,ha.1,ex⟩
    obtain ⟨d,ed⟩ := S.entering ha no
    refine ⟨d,?_⟩
    intro z
    constructor
    · rintro ⟨hz,_,ex⟩
      exact (S.C.net.active_exit S.D hz ed).mp ex
    · intro hz
      exact ⟨hz.1,ha.1,(S.C.net.active_exit S.D hz.1 ed).mpr hz⟩

theorem orders (h : ∀ j, j ≤ m → H j) : S.layout.Orders := by
  have last := (S.main (h m (Nat.le_refl _))).ends.2
  refine ⟨Flip.symm,Flip.symm,S.final_regular last,fun _ _ hy => hy.1,
    ?_,?_,?_,?_,?_,?_,fun _ _ _ _ q => S.exterior_flip _ q,
    fun _ _ _ _ q => S.exterior_flip _ q⟩
  · intro κ y hy bad
    exact ⟨hy,(S.ring y).fault_active ((S.ring y).kind_eq.mp bad)⟩
  · intro κ y a
    cases e : (S.ring y).kind with
    | none => exact .inl e
    | some i =>
      have eq := (S.ring y).active_fault a.2 ((S.ring y).kind_eq.mp e)
      subst i
      exact .inr e
  · intro κ
    by_cases any : ∃ y, S.active κ y
    · obtain ⟨_,hy⟩ := any
      obtain ⟨d,ed⟩ := S.active_head hy
      obtain ⟨z,path⟩ := active_order S.C.net (oneEndedA h) S.left S.right d
      exact .inr ⟨z,path.congr (fun y => (ed y).symm)⟩
    · exact .inl (fun y hy => any ⟨y,hy⟩)
  · rintro κ y _ _ ⟨x,hx,rfl⟩
    exact ⟨x,(S.ring y).block_valid hx,rfl⟩
  · rintro x _ y _ _ ⟨u,_,rfl⟩ ⟨v,_,e⟩
    exact (S.D.paste_inj e).2.symm
  · rintro y b c _ ⟨x,hx,rfl⟩ ⟨z,hz,e⟩
    have eq := (S.D.paste_inj e).1
    subst z
    exact hx.2.symm.trans hz.2

def image (y : State m) (T : State (k+1) → Prop) (z : State (k+1+m)) :=
  ∃ x, T x ∧ S.pack y x = z

theorem core_iff (y : State m) (κ : Kind) (z : State (k+1+m)) :
    S.layout.core κ y z ↔
      S.image y (fun x => (S.ring y).G.Valid x ∧ ¬ (S.ring y).Block κ x) z := by
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,n⟩
    exact ⟨_,⟨hx,fun b => n ⟨_,b,rfl⟩⟩,rfl⟩
  · rintro ⟨x,⟨hx,n⟩,rfl⟩
    refine ⟨⟨_,hx,rfl⟩,?_⟩
    rintro ⟨v,hv,e⟩
    exact n ((S.D.paste_inj e).1 ▸ hv)

theorem image_path {y : State m} {T : State (k+1) → Prop} {u v : State (k+1)}
    (h : Hamilton T Flip u v) :
    Hamilton (S.image y T) Flip (S.pack y u) (S.pack y v) :=
  h.map (S.pack y) (fun _ _ _ _ e => (S.D.paste_inj e).1)
    (fun _ _ _ _ edge => S.pack_flip y edge) (fun _ => Iff.rfl)

theorem K_match {i j : State m} {e : Nat} (ai : S.active (.F e) i)
    (aj : S.active (.F e) j) {z : State (k+1)} (hz : (S.ring i).K e z) :
    (S.ring j).K e z := by
  obtain ⟨b,hb,rfl⟩ := ((S.ring i).horizontal ai.2 _).mp hz
  exact ((S.ring j).horizontal aj.2 _).mpr ⟨b,(S.usable_iff ai.1 aj.1 b).mp hb,rfl⟩

theorem pieces (h : H k) : S.layout.Pieces := by
  constructor
  · intro b y _ bad
    obtain ⟨p,q,x,z,u,v,a,c⟩ := (S.ring y).twin_paths h ((S.ring y).kind_eq.mp bad)
    exact ⟨_,_,_,_,Detour.imageMark u (S.pack y)
      (fun _ _ _ _ eq => (S.D.paste_inj eq).1) (fun _ _ _ _ f => S.pack_flip y f)
      (S.core_iff y (.A b)),Detour.imageMark v (S.pack y)
      (fun _ _ _ _ eq => (S.D.paste_inj eq).1) (fun _ _ _ _ f => S.pack_flip y f)
      (fun _ => Iff.rfl),S.pack_flip y a,S.pack_flip y c⟩
  · intro b y hy
    exact S.image_path (y := y) ((S.ring y).sheet_path h hy.2.2)
  · intro b i j _ _ adj
    exact ⟨S.exterior_flip _ adj,S.exterior_flip _ adj⟩
  · intro e y _ bad
    have p := (S.ring y).punctured h ((S.ring y).kind_eq.mp bad)
    exact (S.image_path (y := y) p).congr (fun z => (S.core_iff y (.F e) z).symm)
  · rintro e y hy _ _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ ne
    exact S.image_path (y := y) ((S.ring y).horizontal_path hy.2 hx hz
      (fun eq => ne (congrArg _ eq)))
  · rintro e i j ai aj adj _ _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ ne
    refine ⟨S.pack j x,S.pack j z,⟨x,S.K_match ai aj hx,rfl⟩,
      ⟨z,S.K_match ai aj hz,rfl⟩,?_,S.exterior_flip _ adj,S.exterior_flip _ (Flip.symm adj)⟩
    exact fun eq => ne (congrArg _ (S.D.paste_inj eq).1)

/-- Conditional only on the regular host paths and smaller lines.
All auxiliary order selection, transfers and error-free coverage of
defective rows are part of this theorem. -/
theorem assemble (h : ∀ j, j < k+1+m → H j) (hosts : S.layout.Hosts) :
    Hamilton S.C.Valid Flip S.C.left S.C.right := by
  have path := Layout.assemble (S.orders fun j hj => h j (by omega))
    (S.pieces (h k (by omega))) hosts (S.main (h m (by omega)))
  change Hamilton (fun z => ∃ y, S.rows y ∧ S.row y z) Flip
    (S.pack S.first S.l) S.C.right at path
  rw [S.pack_first] at path
  exact path.congr (S.C.net.rows_valid S.D)

end Scene
end Pivot
