module
public import ErdosPosa.Retirement

@[expose] public section
namespace ErdosPosa

/-- The pieces used in the incidence reduction. Each component is active and
has an enumerated external neighborhood, disjoint from every old component. -/
structure Pieces {V P C : Type} (H : Graph P) (G : Graph V)
    (R : Region V) (d : Nat) where
  component : C → Region V
  neighborhood : C → List V
  active : ∀ {c v}, component c v → R v
  free : ∀ c, ¬HasModel H G (component c)
  boundary : ∀ {c x y}, component c x → R y → G.adj x y →
    component c y ∨ y ∈ neighborhood c
  outside : ∀ {c e v}, component c v → v ∉ neighborhood e
  degree : ∀ c, (neighborhood c).length ≤ d

def Pieces.union {V P C : Type} {H : Graph P} {G : Graph V} {R : Region V} {d : Nat}
    (p : Pieces (C := C) H G R d) (S : List C) : Region V :=
  fun v => ∃ c ∈ S, p.component c v

theorem Pieces.union_free {V P C : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d : Nat} (p : Pieces (C := C) H G R d)
    (anchor : P) (hc : Connected H) (S : List C) :
    ¬HasModel H G (p.union S) := by
  intro ⟨M, hm⟩
  obtain ⟨v,hv⟩ := M.inhabit anchor
  obtain ⟨c,_,hcv⟩ := hm ⟨anchor,hv⟩
  apply p.free c
  refine ⟨M, M.propagate hc (fun hx hy he => ?_) ⟨anchor,hv⟩ hcv⟩
  obtain ⟨_,_,hcomp⟩ := hm hy
  exact (p.boundary hx (p.active hcomp) he).elim id
    (fun hb => False.elim (p.outside hcomp hb))

theorem incident_list_length_bound {V C : Type} {f : C → List V} {d : Nat}
    (hf : ∀ c, (f c).length ≤ d) (S : List C) :
    (S.flatMap f).length ≤ S.length*d := by
  induction S with
  | nil => simp
  | cons c S ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have hd := hf c
    omega

/-- The cost computation for §4.1, after lifting the small model to a union of
listed components and terminals. The completely unrestricted sizes of the
components do not appear in the cost bound. -/
def Pieces.toRetirement {V P C : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d : Nat} (p : Pieces (C := C) H G R d)
    (anchor : P) (hc : Connected H) (S : List C) (Z : List V)
    (out : ∀ {v}, p.union S v → v ∉ Z)
    (M : Model H G) (active : M.In R)
    (whereModel : M.In (fun v => p.union S v ∨ v ∈ Z)) :
    Retirement H G R (Z.length + S.length*d) where
  inside := p.union S
  boundary := Z ++ S.flatMap p.neighborhood
  size := by
    simp only [List.length_append]
    exact Nat.add_le_add_left (incident_list_length_bound p.degree S) _
  inside_active := by
    rintro v ⟨c,_,hv⟩
    exact p.active hv
  separate := by
    intro v hv hb
    rcases List.mem_append.mp hb with hz | hs
    · exact out hv hz
    · obtain ⟨c,_,hcv⟩ := hv
      obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hs
      exact p.outside hcv he
  closed := by
    rintro x y ⟨c,hc,hx⟩ hy he
    rcases p.boundary hx hy he with hy' | hy'
    · exact Or.inl ⟨c,hc,hy'⟩
    · exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hy'⟩))
  free := p.union_free anchor hc S
  witness := M
  located := fun {_} hv => ⟨active hv, (whereModel hv).imp id (List.mem_append_left _)⟩

/-- Clique contraction argument not required here: a certificate of disjoint
connected fibers, with an edge realizing every adjacency in J, *is* a minor. -/
def incidenceSupport {V P C X : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d : Nat} {J : Graph (X ⊕ C)}
    (p : Pieces (C := C) H G R d) (anchor : P) (hc : Connected H)
    (Q : Model H J) (lift : Model J G) (hlift : lift.In R)
    (root : X → V)
    (terminal : ∀ x v, lift.branch (.inl x) v → v = root x)
    (component : ∀ c v, lift.branch (.inr c) v → p.component c v)
    (S : List C) (Z : List X)
    (hs : ∀ ⦃c⦄, Q.support (.inr c) → c ∈ S)
    (hz : ∀ ⦃x⦄, Q.support (.inl x) → x ∈ Z)
    (out : ∀ {v}, p.union S v → v ∉ Z.map root) :
    Retirement H G R ((Z.map root).length + S.length*d) :=
  p.toRetirement anchor hc S (Z.map root) out (Q.compose lift)
    (fun {_} hv => hlift (Q.compose_subset lift hv))
    (by
      rintro v ⟨i,j,hij,hjv⟩
      cases j with
      | inl x => exact Or.inr (List.mem_map.mpr ⟨x, hz ⟨i,hij⟩, (terminal x v hjv).symm⟩)
      | inr c => exact Or.inl ⟨c, hs ⟨i,hij⟩, component c v hjv⟩)

end ErdosPosa
