module
public import Pivot.Chain.Box
public import Pivot.Chain.Erase

/-!
# Strips displaying an edge in every horizontal clique

The first construction prescribes one letter at each end of a strip
with at least two rows. The second returns to a different letter in
the first row. The witness remembers all horizontal edges at once.
-/
@[expose] public section
namespace Pivot
open Detour Line

namespace Stripes
variable {Y : Type} {S : Y → Prop} {Q : Y → Y → Prop} {u v : Y}
  {a b : Nat} (X : List Nat)

def Many (X : List Nat) := ∃ a b c, a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
def Band (S : Y → Prop) (X : List Nat) (w : Y × Nat) := S w.1 ∧ w.2 ∈ X

def MarkedBand (S : Y → Prop) (Q : Y → Y → Prop) (X : List Nat) (u v : Y × Nat) :=
  ∃ t : Tour (Band S X) (StripAdj Q) u v,
    ∀ y, S y → t.Shows (fun z => z.1 = y)

theorem MarkedBand.congr {T : Y → Prop} {s t : Y × Nat}
    (h : MarkedBand S Q X s t) (e : ∀ i, S i ↔ T i) : MarkedBand T Q X s t :=
  (show S = T from funext fun i => propext (e i)) ▸ h

theorem single (u : Y) (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    MarkedBand (fun y => y = u) Q X (u,a) (u,b) := by
  obtain ⟨t⟩ := Tour.exists_of ((clique X ha hb ne).atPosition u Q)
  refine ⟨t,?_⟩
  rintro y rfl
  exact (t.shows (by simp [ne])).mono (fun _ h => h.1)

private theorem across (many : Many X) (ys : List Y) (nd : ys.Nodup)
    (walk : Steps Q ys) (hd : ys.head? = some u) (tl : ys.getLast? = some v)
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b ∨ u ≠ v) :
    MarkedBand (fun y => y ∈ ys) Q X (u,a) (v,b) := by
  induction ys generalizing u a with
  | nil => contradiction
  | cons i ys ih =>
    have e : i = u := Option.some.inj hd
    subst u
    cases ys with
    | nil =>
      have e : i = v := Option.some.inj tl
      subst v
      exact (single X (Q := Q) i ha hb (ne.resolve_right (fun h => h rfl))).congr X (by simp)
    | cons j js =>
      obtain ⟨c,hc,ac,cb⟩ := thirdLabel many a b
      obtain ⟨ni,n⟩ := List.nodup_cons.mp nd
      obtain ⟨p,hp⟩ := single X (Q := Q) i ha hc ac
      obtain ⟨q,hq⟩ := ih n walk.2 (u := j) rfl (by simpa using tl) hc (.inl cb)
      have dis : ∀ w, Band (fun y => y = i) X w → Band (fun y => y ∈ j::js) X w → False :=
        fun w h k => ni (h.1 ▸ k.1)
      have edge : StripAdj Q (i,c) (j,c) := .inl ⟨walk.1,rfl⟩
      have eq : ∀ w, Band (fun y => y = i) X w ∨ Band (fun y => y ∈ j::js) X w ↔
          Band (fun y => y ∈ i::j::js) X w := by simp [Band,or_and_right]
      refine ⟨(p.join q dis edge).congr eq,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact ((hp y h).before q dis edge).congr eq
      · exact ((hq y h).after p dis edge).congr eq

theorem forward (h : Hamilton S Q u v) (many : Many X)
    (ha : a ∈ X) (hb : b ∈ X) (ne : u ≠ v) :
    MarkedBand S Q X (u,a) (v,b) := by
  obtain ⟨ys,nd,mem,steps,hd,tl⟩ := h
  exact (across X many ys nd steps hd tl ha hb (.inr ne)).congr X mem

private theorem back (many : Many X) (sym : ∀ {i j}, Q i j → Q j i)
    (ys : List Y) (nd : ys.Nodup) (walk : Steps Q ys)
    (hd : ys.head? = some u) (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    MarkedBand (fun y => y ∈ ys) Q X (u,a) (u,b) := by
  induction ys generalizing u a with
  | nil => contradiction
  | cons i ys ih =>
    have e : i = u := Option.some.inj hd
    subst u
    cases ys with
    | nil => exact (single X (Q := Q) i ha hb ne).congr X (by simp)
    | cons j js =>
      obtain ⟨c,hc,ac,cb⟩ := thirdLabel many a b
      obtain ⟨ni,n⟩ := List.nodup_cons.mp nd
      obtain ⟨A,_,mem⟩ := nodupSelect X (fun d => d ≠ b)
      obtain ⟨p,hp⟩ := single A (Q := Q) i ((mem _).mpr ⟨ha,ne⟩) ((mem _).mpr ⟨hc,cb⟩) ac
      obtain ⟨q,hq⟩ := ih n walk.2 (u := j) rfl hc cb
      let z := Tour.single (i,b) (StripAdj Q)
      have dis : ∀ w, Band (fun y => y = i) A w → Band (fun y => y ∈ j::js) X w → False :=
        fun w h k => ni (h.1 ▸ k.1)
      have edge : StripAdj Q (i,c) (j,c) := .inl ⟨walk.1,rfl⟩
      have dis' : ∀ w, (Band (fun y => y = i) A w ∨ Band (fun y => y ∈ j::js) X w) →
          w = (i,b) → False := by
        rintro _ (a | b) rfl
        · exact ((mem _).mp a.2).2 rfl
        · exact ni b.1
      have edge' : StripAdj Q (j,b) (i,b) := .inl ⟨sym walk.1,rfl⟩
      have eq : ∀ w, (Band (fun y => y = i) A w ∨ Band (fun y => y ∈ j::js) X w) ∨
          w = (i,b) ↔ Band (fun y => y ∈ i::j::js) X w := by
        rintro ⟨y,d⟩
        simp only [Band,mem,List.mem_cons,Prod.mk.injEq]
        by_cases h : d = b
        · simp [h,hb,or_comm]
        · simp [h,or_and_right]
      refine ⟨((p.join q dis edge).join z dis' edge').congr eq,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact (((hp y h).before q dis edge).before z dis' edge').congr eq
      · exact (((hq y h).after p dis edge).before z dis' edge').congr eq

theorem returnTo (h : Hamilton S Q u v) (many : Many X)
    (sym : ∀ {i j}, Q i j → Q j i) (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    MarkedBand S Q X (u,a) (u,b) := by
  obtain ⟨ys,nd,mem,steps,hd,_⟩ := h
  exact (back X many sym ys nd steps hd ha hb ne).congr X mem

end Stripes

namespace Ring
variable {k : Nat} (P : Ring k)

def Layer (T : State k → Prop) (A : Nat → Prop) (x : State (k+1)) :=
  T (x ∘ Fin.succ) ∧ A (x 0)

theorem layer_iff (T : State k → Prop) (A : Nat → Prop) (x : State (k+1)) :
    Layer T A x ↔ ∃ y : State k × Nat, (T y.1 ∧ A y.2) ∧ addFirst y.2 y.1 = x := by
  constructor
  · rintro ⟨t,a⟩
    exact ⟨(x ∘ Fin.succ,x 0),⟨t,a⟩,addFirst_eta x⟩
  · rintro ⟨⟨y,b⟩,⟨hy,hb⟩,rfl⟩
    exact ⟨hy,hb⟩

theorem lay_flip {u v : State k × Nat} (e : StripAdj Flip u v) :
    Flip (addFirst u.2 u.1) (addFirst v.2 v.1) := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  rcases e with ⟨ef,ea⟩ | ⟨ey,eb⟩
  · change a=b at ea
    subst b
    exact rest_flip _ ef
  · change x=y at ey
    subst y
    exact first_flip _ eb

theorem lay_path {T : State k → Prop} {A : Nat → Prop} {x y : State k} {a b : Nat}
    (h : Hamilton (fun z : State k × Nat => T z.1 ∧ A z.2)
      (StripAdj Flip) (x,a) (y,b)) :
    Hamilton (Layer T A) Flip (addFirst a x) (addFirst b y) := by
  exact h.map (fun z => addFirst z.2 z.1)
    (fun _ _ _ _ eq => Prod.ext (addFirst_inj eq).2 (addFirst_inj eq).1)
    (fun _ _ _ _ f => lay_flip f) (layer_iff T A)

theorem lay_from {T : State k → Prop} {A : Nat → Prop} {x y : State k} {a : Nat}
    (h : Hamilton T Flip x y) (L : List Nat) (mem : ∀ i, i ∈ L ↔ A i) (ha : A a) :
    ∃ b, A b ∧ Hamilton (Layer T A) Flip (addFirst a x) (addFirst b y) := by
  obtain ⟨b,hb,p⟩ := h.strip_from L ((mem _).mpr ha)
  exact ⟨b,(mem _).mp hb,lay_path (p.congr (fun z => and_congr_right (fun _ => mem _)))⟩

def MarkedGreen (u v : State (k+1)) :=
  ∃ t : Tour (Layer P.Green P.Usable) Flip u v,
    ∀ e, P.LastExit e → t.Shows (P.K e)

theorem green_marks {L : List Nat} (mem : ∀ i, i ∈ L ↔ P.Usable i)
    {x y : State k} {a b : Nat} (h : Stripes.MarkedBand P.Green Flip L (x,a) (y,b)) :
    P.MarkedGreen (addFirst a x) (addFirst b y) := by
  obtain ⟨p,marks⟩ := h
  let f : State k × Nat → State (k+1) := fun z => addFirst z.2 z.1
  have inj : ∀ i, Stripes.Band P.Green L i → ∀ j, Stripes.Band P.Green L j → f i = f j → i = j :=
    fun _ _ _ _ eq => Prod.ext (addFirst_inj eq).2 (addFirst_inj eq).1
  have step : ∀ i, Stripes.Band P.Green L i → ∀ j, Stripes.Band P.Green L j →
      StripAdj Flip i j → Flip (f i) (f j) := fun _ _ _ _ e => lay_flip e
  have sub : ∀ z, Layer P.Green P.Usable z ↔ ∃ i, Stripes.Band P.Green L i ∧ f i = z := by
    intro z
    rw [layer_iff]
    simp only [Stripes.Band,f,mem]
  refine ⟨p.map f inj step sub,?_⟩
  intro e he
  obtain ⟨i,j,edge,si,sj⟩ := marks _ (P.ray_green he)
  have kvalid : ∀ z, z ∈ p.order → z.1 = P.rayTail e → P.K e (f z) := by
    rintro ⟨u,c⟩ hz hu
    change u = _ at hu
    subst u
    exact (P.horizontal he _).mpr ⟨c,(mem _).mp ((p.mem _).mp hz).2,rfl⟩
  exact ⟨_,_,edge.map f,kvalid _ edge.mem.1 si,kvalid _ edge.mem.2 sj⟩

theorem exits_list : ∃ X : List Nat, ∀ i, i ∈ X ↔ Exit P.G 0 i := by
  obtain ⟨X,_,m⟩ := nodupSelect (P.G.labels 0) (fun i => P.G.head 0 i = none)
  exact ⟨X,m⟩

theorem exits_usable {d : Nat} (h : Exit P.G 0 d) : P.Usable d :=
  ⟨h.1,by rw [h.2]; exact nofun⟩

theorem left_usable : P.Usable P.a := P.exits_usable P.exit_a

theorem step_usable : P.Usable (P.c 0) := by
  have hk := P.size
  have h := P.forward 0 (by simp; omega)
  exact ⟨h.1,by rw [h.2]; simp [rightHead,show 0 < k by omega,Fin.ext_iff]⟩

theorem step_nonexit : ¬ Exit P.G 0 (P.c 0) := by
  intro h
  have hk := P.size
  have e := h.2
  rw [(P.forward _ (by simp; omega)).2] at e
  simp [rightHead,show 0 < k by omega] at e

theorem usable_list (wide : ¬ Binary P.G P.l P.c 0) :
    ∃ L : List Nat, (∀ i, i ∈ L ↔ P.Usable i) ∧ Stripes.Many L := by
  obtain ⟨X,_,mem⟩ := nodupSelect (P.G.labels 0) (fun i => P.G.head 0 i ≠ some 0)
  refine ⟨X,mem,?_⟩
  apply Classical.byContradiction
  intro bad
  apply wide
  intro i hi
  by_cases loop : P.G.head 0 i = some 0
  · exact .inl loop
  by_cases hl : i = P.l 0
  · exact .inr (.inl hl)
  by_cases hc : i = P.c 0
  · exact .inr (.inr hc)
  exact (bad ⟨i,P.a,P.c 0,(mem _).mpr ⟨hi,loop⟩,(mem _).mpr P.left_usable,
    (mem _).mpr P.step_usable,hl,hc,P.diff 0⟩).elim

theorem two_green {x y : State k} {a b : Nat} (h : Hamilton P.Green Flip x y)
    (wide : ¬ Binary P.G P.l P.c 0) (hx : P.Usable a) (hy : P.Usable b)
    (ne : x ≠ y) : P.MarkedGreen (addFirst a x) (addFirst b y) := by
  obtain ⟨L,mem,many⟩ := P.usable_list wide
  exact P.green_marks mem (Stripes.forward L h many ((mem _).mpr hx) ((mem _).mpr hy) ne)

theorem return_green {x y : State k} {a b : Nat} (h : Hamilton P.Green Flip x y)
    (wide : ¬ Binary P.G P.l P.c 0) (hx : P.Usable a) (hy : P.Usable b)
    (ne : a ≠ b) : P.MarkedGreen (addFirst a x) (addFirst b x) := by
  obtain ⟨L,mem,many⟩ := P.usable_list wide
  exact P.green_marks mem (Stripes.returnTo L h many Flip.symm ((mem _).mpr hx) ((mem _).mpr hy) ne)

def Other (X : State k → Prop) := Layer X (Exit P.G 0)

theorem all_layers (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G) (z : State (k+1)) :
    (P.Other P.Rest z ∨ Layer P.Green P.Usable z) ∨ P.Other P.Blue z ↔ P.G.Valid z := by
  have h := P.legal_labels nj ni (z 0) (z ∘ Fin.succ)
  rw [addFirst_eta] at h
  rw [h]
  simp only [Other,Layer,or_and_right]
  grind

theorem join_layers (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    {x y u v : State k} {a b : Nat}
    (pre : Hamilton (P.Other P.Rest) Flip P.l (addFirst a x)) (sx : Flip x u)
    (mid : P.MarkedGreen (addFirst a u) (addFirst b v)) (sy : Flip v y)
    (post : Hamilton (P.Other P.Blue) Flip (addFirst b y) P.E) :
    P.MarkedOrder P.LastExit P.l P.E := by
  obtain ⟨l⟩ := Tour.exists_of pre
  obtain ⟨m,marks⟩ := mid
  obtain ⟨r⟩ := Tour.exists_of post
  have d : ∀ z, P.Other P.Rest z → Layer P.Green P.Usable z → False :=
    fun z h g => h.1.2 g.1.1
  have d' : ∀ z, P.Other P.Rest z ∨ Layer P.Green P.Usable z → P.Other P.Blue z → False := by
    rintro z (h | g) b
    · exact h.1.2 b.1.1
    · exact P.blue_not_green b.1 g.1
  let l' := l.join m d (rest_flip a sx)
  let both := l'.join r d' (rest_flip b sy)
  refine ⟨both.congr (P.all_layers nj ni),?_⟩
  intro e he
  exact ((((marks e he).after l d (rest_flip a sx)).before r d' (rest_flip b sy))).congr
    (P.all_layers nj ni)

theorem separated_green (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    (wide : ¬ Binary P.G P.l P.c 0)
    {w x y z : State k} (pre : Hamilton P.Rest Flip P.L w) (wx : Flip w x)
    (green : Hamilton P.Green Flip x y) (yz : Flip y z) (blue : Hamilton P.Blue Flip z P.R)
    (diff : x ≠ y) : P.MarkedOrder P.LastExit P.l P.E := by
  obtain ⟨X,mem⟩ := P.exits_list
  obtain ⟨a,ha,l⟩ := lay_from pre X mem P.exit_a
  obtain ⟨b,hb,r⟩ := lay_from (blue.rev Flip.symm) X mem P.exit_a
  rw [P.left_eq] at l
  rw [P.break_eq] at r
  exact P.join_layers nj ni l wx
    (P.two_green green wide (P.exits_usable ha) (P.exits_usable hb) diff)
    yz (r.rev Flip.symm)

end Ring
end Pivot
