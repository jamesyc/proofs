module
public import Pivot.Chain.Splice

/-!
# A Hamilton order with its simultaneous cuts

Keeping a witness list makes it possible to distinguish one order
with several marks from several orders with one mark each. Cuts can
be transported through a map, reversal, and concatenation.
-/
@[expose] public section
namespace Pivot.Detour
variable {V W : Type} {x y z w : V} {xs ys : List V} {R : V → V → Prop}

theorem Across.split (h : Across xs x y) : ∃ pre post, xs = pre ++ x :: y :: post := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => contradiction
    | cons b bs =>
      rcases h with ⟨rfl,rfl⟩ | h
      · exact ⟨[],bs,rfl⟩
      obtain ⟨p,q,e⟩ := ih h
      exact ⟨a::p,q,by simp [e]⟩

theorem Across.after (pre : List V) (h : Across xs x y) : Across (pre ++ xs) x y := by
  induction pre with
  | nil => exact h
  | cons a as ih =>
    change Across (a :: (as ++ xs)) x y
    cases e : as ++ xs with
    | nil => rw [e] at ih; contradiction
    | cons b bs => exact .inr (e ▸ ih)

theorem Across.before (h : Across xs x y) (post : List V) : Across (xs ++ post) x y := by
  obtain ⟨p,q,rfl⟩ := h.split
  rw [List.append_assoc]
  exact Across.after p (.inl ⟨rfl,rfl⟩)

theorem Across.reverse (h : Across xs x y) : Across xs.reverse y x := by
  obtain ⟨p,q,rfl⟩ := h.split
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
  exact Across.after q.reverse (.inl ⟨rfl,rfl⟩)

theorem Across.map (h : Across xs x y) (f : V → W) : Across (xs.map f) (f x) (f y) := by
  obtain ⟨p,q,rfl⟩ := h.split
  rw [List.map_append,List.map_cons,List.map_cons]
  exact Across.after _ (.inl ⟨rfl,rfl⟩)

theorem Across.seam (left : xs.getLast? = some x) (right : ys.head? = some y) :
    Across (xs ++ ys) x y := by
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp left
  obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp right
  rw [List.append_assoc]
  exact Across.after p (.inl ⟨rfl,rfl⟩)

theorem Across.step (h : Across xs x y) (s : Steps R xs) : R x y := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => contradiction
    | cons b bs =>
      rcases h with ⟨rfl,rfl⟩ | h
      · exact s.1
      · exact ih h s.2

theorem steps_of_across (h : ∀ x y, Across xs x y → R x y) : Steps R xs := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      exact ⟨h _ _ (.inl ⟨rfl,rfl⟩),ih (fun x y e => h x y (.inr e))⟩

theorem Across.ne (h : Across xs x y) (nd : xs.Nodup) : x ≠ y := by
  obtain ⟨p,q,rfl⟩ := h.split
  exact fun e => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [e])

structure Tour (S : V → Prop) (R : V → V → Prop) (x y : V) where
  order : List V
  nd : order.Nodup
  mem : ∀ v, v ∈ order ↔ S v
  steps : Steps R order
  head : order.head? = some x
  last : order.getLast? = some y

namespace Tour
variable {S T : V → Prop} (p : Tour S R x y)

theorem exists_of (h : Hamilton S R x y) : Nonempty (Tour S R x y) := by
  obtain ⟨xs,n,m,s,a,b⟩ := h
  exact ⟨⟨xs,n,m,s,a,b⟩⟩

include p in
theorem path : Hamilton S R x y := ⟨p.order,p.nd,p.mem,p.steps,p.head,p.last⟩

def congr (e : ∀ v, S v ↔ T v) : Tour T R x y where
  order := p.order
  nd := p.nd
  mem v := (p.mem v).trans (e v)
  steps := p.steps
  head := p.head
  last := p.last

def reverse (sym : ∀ {a b}, R a b → R b a) : Tour S R y x where
  order := p.order.reverse
  nd := (List.reverse_perm p.order).symm.nodup p.nd
  mem v := by simpa using p.mem v
  steps := steps_of_across fun _ _ h =>
    sym (Across.step (by simpa using h.reverse) p.steps)
  head := by simpa using p.last
  last := by simpa using p.head

def join (q : Tour T R z w) (disj : ∀ v, S v → T v → False) (edge : R y z) :
    Tour (fun v => S v ∨ T v) R x w where
  order := p.order ++ q.order
  nd := List.nodup_append.mpr ⟨p.nd,q.nd,fun v h a g e => by
    subst a; exact disj v ((p.mem v).mp h) ((q.mem v).mp g)⟩
  mem v := by rw [List.mem_append,p.mem,q.mem]
  steps := p.steps.join q.steps p.last q.head edge
  head := by simp [List.head?_append,p.head]
  last := by simp [List.getLast?_append,q.last]

def Shows (U : V → Prop) := ∃ a b, Across p.order a b ∧ U a ∧ U b

theorem shows (h : x ≠ y) : p.Shows S := by
  have many : ∃ z zs, p.order = x :: z :: zs := by
    obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp p.head
    cases l with
    | nil =>
      have l := p.last
      rw [e] at l
      exact (h (Option.some.inj l)).elim
    | cons z zs => exact ⟨z,zs,e⟩
  obtain ⟨z,zs,e⟩ := many
  have edge : Across p.order x z := by rw [e]; exact .inl ⟨rfl,rfl⟩
  exact ⟨x,z,edge,(p.mem _).mp edge.mem.1,(p.mem _).mp edge.mem.2⟩

theorem Shows.before {p : Tour S R x y} {U : V → Prop} (h : p.Shows U)
    (q : Tour T R z w) (disj : ∀ a, S a → T a → False) (edge : R y z) :
    (p.join q disj edge).Shows U := by
  obtain ⟨a,b,e,g,f⟩ := h
  exact ⟨_,_,e.before _,g,f⟩

theorem Shows.after {q : Tour T R z w} {U : V → Prop} (h : q.Shows U)
    (p : Tour S R x y) (disj : ∀ a, S a → T a → False) (edge : R y z) :
    (p.join q disj edge).Shows U := by
  obtain ⟨a,b,e,g,f⟩ := h
  exact ⟨_,_,Across.after _ e,g,f⟩

theorem Shows.rev {p : Tour S R x y} {U : V → Prop} (h : p.Shows U)
    (sym : ∀ {a b}, R a b → R b a) : (p.reverse sym).Shows U := by
  obtain ⟨a,b,e,g,f⟩ := h
  exact ⟨_,_,e.reverse,f,g⟩

theorem Shows.mono {p : Tour S R x y} {U W : V → Prop} (h : p.Shows U)
    (larger : ∀ v, U v → W v) : p.Shows W := by
  obtain ⟨a,b,e,g,f⟩ := h
  exact ⟨_,_,e,larger _ g,larger _ f⟩

theorem Shows.congr {p : Tour S R x y} {U : V → Prop} (h : p.Shows U)
    (e : ∀ v, S v ↔ T v) : (p.congr e).Shows U := h

def edges {Q : V → V → Prop} (map : ∀ a, S a → ∀ b, S b → R a b → Q a b) :
    Tour S Q x y :=
  ⟨_,p.nd,p.mem,p.steps.monoOn (fun a ha b hb => map a ((p.mem a).mp ha)
    b ((p.mem b).mp hb)),p.head,p.last⟩

def single (x : V) (R : V → V → Prop) : Tour (fun z => z = x) R x x :=
  ⟨[x],by simp,by simp,trivial,rfl,rfl⟩

def map {U : W → Prop} {Q : W → W → Prop} (f : V → W)
    (inj : ∀ i, S i → ∀ j, S j → f i = f j → i = j)
    (step : ∀ i, S i → ∀ j, S j → R i j → Q (f i) (f j))
    (onto : ∀ z, U z ↔ ∃ i, S i ∧ f i = z) :
    Tour U Q (f x) (f y) where
  order := p.order.map f
  nd := by
    have all : ∀ z ∈ p.order, S z := fun z => (p.mem z).mp
    have n := p.nd
    generalize p.order = l at n all ⊢
    induction l with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp n
      refine List.nodup_cons.mpr ⟨?_,ih b (fun _ h => all _ (List.mem_cons_of_mem _ h))⟩
      intro h
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
      have e := inj u (all _ (List.mem_cons_of_mem _ hu)) z (all _ (by simp)) eq
      exact a (e ▸ hu)
  mem z := by simp only [onto,List.mem_map,p.mem]
  steps := by
    have all : ∀ z ∈ p.order, S z := fun z => (p.mem z).mp
    have s := p.steps
    generalize p.order = l at s all ⊢
    induction l with
    | nil => trivial
    | cons z zs ih =>
      cases zs with
      | nil => trivial
      | cons a as =>
        exact ⟨step _ (all z (by simp)) _ (all a (by simp)) s.1,
          ih s.2 (fun _ h => all _ (List.mem_cons_of_mem _ h))⟩
  head := by simp [List.head?_map,p.head]
  last := by simp [List.getLast?_map,p.last]

end Tour

theorem Route.map {I : Type} {S : V → Prop} {p q : I → V} {U : W → Prop}
    {Q : W → W → Prop} (r : Route S R x y p q) (f : V → W)
    (inj : ∀ i, S i → ∀ j, S j → f i = f j → i = j)
    (step : ∀ i, S i → ∀ j, S j → R i j → Q (f i) (f j))
    (onto : ∀ z, U z ↔ ∃ i, S i ∧ f i = z) :
    Route U Q (f x) (f y) (f ∘ p) (f ∘ q) := by
  obtain ⟨l,nd,mem,s,hd,tl,h⟩ := r
  let t : Tour S (Edge R p q) x y := ⟨l,nd,mem,s,hd,tl⟩
  let u := t.map (Q := Edge Q (f ∘ p) (f ∘ q)) f inj (by
    rintro x sx y sy (a | ⟨i,rfl,rfl⟩)
    · exact .inl (step _ sx _ sy a)
    · exact .inr ⟨i,rfl,rfl⟩) onto
  exact ⟨_,u.nd,u.mem,u.steps,u.head,u.last,fun i => (h i).map f⟩

end Pivot.Detour
