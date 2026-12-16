module
public import Pivot.Chain.Tour
public import Pivot.Chain.Omission

/-!
# Expansion with simultaneous horizontal marks

An expanded row of size at least two displays a horizontal edge in
the expanded path. One can prescribe both ends if a singleton row
occurs anywhere, not just at the initial or final position.
-/
@[expose] public section
namespace Pivot
open Detour
namespace Detour.Tour
variable {V : Type} {S : V → Prop} {R : V → V → Prop} {u v : V}

theorem many (t : Tour S R u v) {x y : V} (hx : S x) (hy : S y) (ne : x ≠ y) :
    t.Shows S := by
  have ax := (t.mem _).mpr hx
  have ay := (t.mem _).mpr hy
  cases e : t.order with
  | nil => simp [e] at ax
  | cons a as =>
    cases as with
    | nil =>
      simp [e] at ax ay
      exact (ne (ax.trans ay.symm)).elim
    | cons b bs =>
      have ed : Across t.order a b := by rw [e]; exact .inl ⟨rfl,rfl⟩
      exact ⟨_,_,ed,(t.mem _).mp ed.mem.1,(t.mem _).mp ed.mem.2⟩
end Detour.Tour

namespace Fibre
variable {A V : Type} {S : A → Prop} {Q : A → A → Prop}
  {F : A → V → Prop} {R : V → V → Prop} {u v : A} {x y : V}

def Ample (S : A → Prop) (F : A → V → Prop) (R : V → V → Prop) (x y : V) : Prop :=
  ∃ t : Tour (fun z => ∃ a, S a ∧ F a z) R x y,
    ∀ a, S a → ∀ z w, F a z → F a w → z ≠ w → t.Shows (F a)

theorem Ample.congr {T : A → Prop} (h : Ample S F R x y) (e : ∀ i, S i ↔ T i) :
    Ample T F R x y :=
  (show S = T from funext fun i => propext (e i)) ▸ h

theorem Ample.reverse (h : Ample S F R x y) (sym : ∀ {a b}, R a b → R b a) :
    Ample S F R y x := by
  obtain ⟨p,m⟩ := h
  exact ⟨p.reverse sym,fun i hi a b f g ne => (m i hi a b f g ne).rev sym⟩

theorem Ample.join {T : A → Prop} {z w : V} (h : Ample S F R x y)
    (g : Ample T F R z w)
    (dis : ∀ i, S i → ∀ j, T j → ∀ p, F i p → F j p → False)
    (edge : R y z) : Ample (fun a => S a ∨ T a) F R x w := by
  obtain ⟨p,m⟩ := h
  obtain ⟨q,n⟩ := g
  have d : ∀ z, (∃ a, S a ∧ F a z) → (∃ b, T b ∧ F b z) → False := by
    rintro z ⟨a,ha,hz⟩ ⟨b,hb,hz'⟩
    exact dis _ ha _ hb _ hz hz'
  refine ⟨(p.join q d edge).congr (by intro; simp only [or_and_right,exists_or]),?_⟩
  rintro a (ha | ha) i j u v ne
  · exact (m a ha _ _ u v ne).before q d edge
  · exact (n a ha _ _ u v ne).after p d edge

theorem Ample.one (i : A) (h : Hamilton (F i) R x y) :
    Ample (fun a => a = i) F R x y := by
  obtain ⟨p⟩ := Tour.exists_of h
  refine ⟨p.congr (by simp),?_⟩
  rintro a rfl z w hz hw ne
  exact p.many hz hw ne

theorem Expansion.sub (e : Expansion S Q F R) {T : A → Prop} (sub : ∀ i, T i → S i) :
    Expansion T Q F R :=
  ⟨fun _ i _ j => e.unique _ (sub _ i) _ (sub _ j),
   fun _ i => e.row _ (sub _ i),fun _ i _ j => e.next _ (sub _ i) _ (sub _ j)⟩

private theorem liftAmple (e : Expansion S Q F R) (xs : List A)
    (nd : xs.Nodup) (mem : ∀ i ∈ xs, S i) (walk : Steps Q xs)
    (hd : xs.head? = some u) (tl : xs.getLast? = some v) (fx : F u x) :
    ∃ y, F v y ∧ Ample (fun i => i ∈ xs) F R x y := by
  induction xs generalizing u x with
  | nil => contradiction
  | cons a as ih =>
    have he : a = u := Option.some.inj hd
    subst u
    have sa := mem a (by simp)
    obtain ⟨b,fb,path⟩ := e.row a sa x fx
    have one := Ample.one a path
    cases as with
    | nil =>
      have he : a = v := Option.some.inj tl
      subst v
      exact ⟨b,fb,one.congr (by simp)⟩
    | cons j js =>
      obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
      obtain ⟨c,fc,q⟩ := e.next a sa j (mem j (by simp)) walk.1 b fb
      have sub : ∀ i ∈ j::js, S i := fun i hi => mem i (List.mem_cons_of_mem _ hi)
      obtain ⟨y,fy,tail⟩ := ih n sub walk.2 (u := j) rfl (by simpa using tl) fc
      refine ⟨y,fy, (one.join tail ?_ q).congr (by simp)⟩
      rintro i rfl k hk z f g
      have eq := e.unique i sa k (sub _ hk) z f g
      exact ne (eq.symm ▸ hk)

theorem Expansion.ample (e : Expansion S Q F R) (h : Hamilton S Q u v) (fx : F u x) :
    ∃ y, F v y ∧ Ample S F R x y := by
  obtain ⟨xs,nd,mem,s,hd,tl⟩ := h
  obtain ⟨y,hy,a⟩ := liftAmple e xs nd (fun i => (mem i).mp) s hd tl fx
  exact ⟨y,hy,a.congr mem⟩

theorem Expansion.prescribe (e : Expansion S Q F R) (h : Hamilton S Q u v)
    (qs : ∀ {a b}, Q a b → Q b a) (rs : ∀ {a b}, R a b → R b a)
    (fx : F u x) (fy : F v y)
    (one : ∃ i, S i ∧ ∀ a b, F i a → F i b → a = b) :
    Ample S F R x y := by
  obtain ⟨i,si,uniq⟩ := one
  by_cases ui : u = i
  · subst i
    obtain ⟨z,fz,t⟩ := e.ample (h.rev qs) fy
    have eq := uniq z x fz fx
    subst z
    exact t.reverse rs
  obtain ⟨j,L,H,l,r,d,mem,ji⟩ := h.cutBefore si ui
  have subL : ∀ a, L a → S a := fun a ha => (mem a).mp (.inl ha)
  have subH : ∀ a, H a → S a := fun a ha => (mem a).mp (.inr ha)
  obtain ⟨p,fp,pL⟩ := (e.sub subL).ample l fx
  obtain ⟨q,fq,pH⟩ := (e.sub subH).ample (r.rev qs) fy
  obtain ⟨q',fq',edge⟩ := e.next j (subL j l.ends.2) i si ji p fp
  have eq := uniq q' q fq' fq
  subst q'
  apply (pL.join (pH.reverse rs) ?_ edge).congr mem
  intro a ha b hb z az bz
  have eq := e.unique a (subL a ha) b (subH b hb) z az bz
  subst b
  exact d a ha hb

end Fibre

namespace Chain
variable {n : Nat} {S : State n → Prop} {i : Fin n} {a b : Nat} {u v : State n}

theorem marked_copy (h : Hamilton S Flip u v) (avoid : ∀ x, S x → x i ≠ b)
    (single : ∃ x, S x ∧ x i ≠ a) :
    Fibre.Ample S (copies i a b) Flip u v := by
  obtain ⟨x,hx,ex⟩ := single
  exact (copy_expansion avoid a).prescribe h Flip.symm Flip.symm (.inl rfl) (.inl rfl)
    ⟨x,hx,fun y z hy hz => by
      have yh : y = x := by simpa [copies,ex] using hy
      have zh : z = x := by simpa [copies,ex] using hz
      exact yh.trans zh.symm⟩

end Chain
end Pivot
