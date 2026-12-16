module
public import Pivot.Local.Optional

/-!
# Simultaneous marked detours

A route records one common order and all cuts to be made in that
order. At a cut the two successive vertices need not be adjacent:
an artificial chord is allowed only when an actual detour replaces
it. The index type need not carry a chosen enumeration.
-/
@[expose] public section
namespace Pivot
namespace Detour
variable {V I : Type} {S : V → Prop} {R : V → V → Prop} {u v : V}
    {p q : I → V} {T : I → V → Prop}

def Across : List V → V → V → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | x :: y :: zs, a, b => (a = x ∧ b = y) ∨ Across (y::zs) a b

theorem Across.mem {xs : List V} {a b : V} (h : Across xs a b) : a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y zs =>
      rcases h with ⟨rfl,rfl⟩ | h
      · simp
      · exact ⟨List.mem_cons_of_mem x (ih h).1,List.mem_cons_of_mem x (ih h).2⟩

def Edge (R : V → V → Prop) (p q : I → V) (a b : V) :=
  R a b ∨ ∃ i, p i = a ∧ q i = b

def Route (S : V → Prop) (R : V → V → Prop) (u v : V) (p q : I → V) : Prop :=
  ∃ xs : List V, xs.Nodup ∧ (∀ x, x ∈ xs ↔ S x) ∧ Steps (Edge R p q) xs ∧
    xs.head? = some u ∧ xs.getLast? = some v ∧ ∀ i, Across xs (p i) (q i)

/-- The part inserted between two consecutive vertices. -/
def Link (T : V → Prop) (R : V → V → Prop) (x y : V) : Prop :=
  ∃ a b, Hamilton T R a b ∧ R x a ∧ R b y

structure Family (S : V → Prop) (R : V → V → Prop) (p q : I → V) (T : I → V → Prop) : Prop where
  separate : ∀ i j, p i = p j → q i = q j → i = j
  outside : ∀ x, S x → ∀ i, T i x → False
  disjoint : ∀ i j x, T i x → T j x → i = j
  through : ∀ i, Link (T i) R (p i) (q i)

private def expanded (xs : List V) (p q : I → V) (T : I → V → Prop) (x : V) : Prop :=
  x ∈ xs ∨ ∃ i, Across xs (p i) (q i) ∧ T i x

private theorem expandList (f : Family S R p q T) (xs : List V) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, S x) (st : Steps (Edge R p q) xs)
    (hd : xs.head? = some u) (tl : xs.getLast? = some v) :
    Hamilton (expanded xs p q T) R u v := by
  induction xs generalizing u with
  | nil => contradiction
  | cons x xs ih =>
    have e : x = u := Option.some.inj hd
    subst u
    cases xs with
    | nil =>
      have e : x = v := Option.some.inj tl
      subst v
      exact (Hamilton.singleton x R).congr (by simp [expanded,Across])
    | cons y ys =>
      have n := List.nodup_cons.mp nd
      have sx := mem x (by simp)
      have h := ih n.2 (fun z hz => mem z (List.mem_cons_of_mem _ hz)) st.2
        (u := y) rfl (by simpa using tl)
      have sep : ∀ z, z = x → expanded (y::ys) p q T z → False := by
        rintro _ rfl (a | ⟨i,_,b⟩)
        · exact n.1 a
        · exact f.outside _ sx _ b
      by_cases cut : ∃ i, p i = x ∧ q i = y
      · obtain ⟨i,pi,qi⟩ := cut
        obtain ⟨a,b,path,enter,leave⟩ := f.through i
        rw [pi] at enter
        rw [qi] at leave
        have first := (Hamilton.singleton x R).join path
          (by rintro _ rfl z; exact f.outside _ sx _ z) enter
        have apart : ∀ z, (z = x ∨ T i z) → expanded (y::ys) p q T z → False := by
          intro z e hz
          rcases e with e | ti
          · exact sep z e hz
          · rcases hz with s | ⟨j,jcut,tj⟩
            · exact f.outside _ (mem z (List.mem_cons_of_mem _ s)) i ti
            · have ej := f.disjoint i j z ti tj
              subst j
              exact n.1 (pi ▸ jcut.mem.1)
        apply (first.join h apart leave).congr
        intro z
        constructor
        · rintro ((rfl | ti) | s | ⟨j,jcut,tj⟩)
          · exact .inl (by simp)
          · exact .inr ⟨i,.inl ⟨pi,qi⟩,ti⟩
          · exact .inl (List.mem_cons_of_mem _ s)
          · exact .inr ⟨j,.inr jcut,tj⟩
        · rintro (s | ⟨j,jcut,tj⟩)
          · rcases List.mem_cons.mp s with e | s
            · exact .inl (.inl e)
            · exact .inr (.inl s)
          · rcases jcut with ⟨pj,qj⟩ | jcut
            · have e := f.separate j i (pj.trans pi.symm) (qj.trans qi.symm)
              subst j
              exact .inl (.inr tj)
            · exact .inr (.inr ⟨j,jcut,tj⟩)
      · have rxy : R x y := st.1.resolve_right cut
        apply ((Hamilton.singleton x R).join h sep rxy).congr
        intro z
        constructor
        · rintro (rfl | s | ⟨j,jcut,tj⟩)
          · exact .inl (by simp)
          · exact .inl (List.mem_cons_of_mem _ s)
          · exact .inr ⟨j,.inr jcut,tj⟩
        · rintro (s | ⟨j,jcut,tj⟩)
          · rcases List.mem_cons.mp s with e | s
            · exact .inl e
            · exact .inr (.inl s)
          · rcases jcut with jh | jh
            · exact (cut ⟨j,jh⟩).elim
            · exact .inr (.inr ⟨j,jh,tj⟩)

/-- Expand all marked edges, retaining every ordinary path vertex exactly
once. No other disjointness or parity condition is necessary. -/
theorem Route.splice (h : Route S R u v p q) (f : Family S R p q T) :
    Hamilton (fun x => S x ∨ ∃ i, T i x) R u v := by
  obtain ⟨xs,nd,mem,st,hd,tl,cuts⟩ := h
  apply (expandList f xs nd (fun z hz => (mem z).mp hz) st hd tl).congr
  intro z
  simp [expanded,mem,cuts]

theorem Link.rev {W : V → Prop} (h : Link W R u v) (sym : ∀ {a b}, R a b → R b a) :
    Link W R v u := by
  obtain ⟨a,b,hp,e,l⟩ := h
  exact ⟨b,a,hp.rev sym,sym l,sym e⟩

end Detour
end Pivot
