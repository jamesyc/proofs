module
public import ErdosPosa.Incidence

@[expose] public section
namespace ErdosPosa

/-- Explicit star contractions on the quotient vertices. A list E of actual
edges realizes the adjacencies used by the quotient model; the fibers can
be trimmed to the center and those endpoints which occur in E. -/
structure TrimmedStars {V Q : Type} (G : Graph V) (K : Graph Q) (E : List (V × V)) where
  fiber : V → Q
  center : Q → V
  center_fiber : ∀ i, fiber (center i) = i
  star : ∀ {i v}, fiber v = i → v = center i ∨ G.adj (center i) v
  realizes : ∀ {i j}, K.adj i j →
    ∃ e ∈ E, fiber e.1 = i ∧ fiber e.2 = j ∧ G.adj e.1 e.2 ∨
      fiber e.2 = i ∧ fiber e.1 = j ∧ G.adj e.2 e.1

def ends {V : Type} (E : List (V × V)) : List V :=
  E.flatMap (fun e => [e.1,e.2])

theorem ends_length {V : Type} (E : List (V × V)) : (ends E).length = 2*E.length := by
  induction E with
  | nil => simp [ends]
  | cons e es ih =>
    simp only [ends, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

def TrimmedStars.lift {V Q : Type} {G : Graph V} {K : Graph Q} {E : List (V × V)}
    (S : TrimmedStars G K E) : Model K G where
  branch i v := S.fiber v = i ∧ (v = S.center i ∨ v ∈ ends E)
  inhabit i := ⟨S.center i, S.center_fiber i, Or.inl rfl⟩
  disjoint := fun a b => a.1.symm.trans b.1
  connected := by
    intro i u v hu hv
    let B := fun x => S.fiber x = i ∧ (x = S.center i ∨ x ∈ ends E)
    have fromCenter : ∀ x, B x → Reach G B (S.center i) x := by
      intro x hx
      rcases S.star hx.1 with heq | he
      · subst x
        exact .refl hx
      · exact (.refl ⟨S.center_fiber i,Or.inl rfl⟩ : Reach G B (S.center i) (S.center i))
          |>.step he hx
    exact (fromCenter u hu).reverse.trans (fromCenter v hv)
  edges := by
    intro i j h
    obtain ⟨e,he,hor⟩ := S.realizes h
    have hfst : e.1 ∈ ends E := List.mem_flatMap.mpr ⟨e,he,by simp⟩
    have hsnd : e.2 ∈ ends E := List.mem_flatMap.mpr ⟨e,he,by simp⟩
    rcases hor with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · exact ⟨e.1,e.2,⟨h₁,Or.inr hfst⟩,⟨h₂,Or.inr hsnd⟩,h₃⟩
    · exact ⟨e.2,e.1,⟨h₁,Or.inr hsnd⟩,⟨h₂,Or.inr hfst⟩,h₃⟩

theorem TrimmedStars.support_bound {V Q P : Type} {G : Graph V} {K : Graph Q}
    {H : Graph P} {E : List (V × V)} (S : TrimmedStars G K E)
    (M : Model H K) (L : List Q) (hL : M.In (fun i => i ∈ L)) :
    ∃ L' : List V, L'.length ≤ L.length+2*E.length ∧
      (M.compose S.lift).In (fun v => v ∈ L') := by
  refine ⟨L.map S.center ++ ends E, ?_, ?_⟩
  · simp [ends_length]
  · rintro v ⟨h,i,hhi,_,hv⟩
    rcases hv with heq | hend
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hL ⟨h,hhi⟩,heq.symm⟩)
    · exact List.mem_append_right _ hend

theorem TrimmedStars.paper_count {V Q P : Type} {G : Graph V} {K : Graph Q}
    {H : Graph P} {E : List (V × V)} (S : TrimmedStars G K E)
    (M : Model H K) (L : List Q) (hL : M.In (fun i => i ∈ L))
    {s m : Nat} (hs : L.length ≤ s) (he : E.length ≤ s+m) :
    ∃ L' : List V, L'.length ≤ 3*s+2*m ∧
      (M.compose S.lift).In (fun v => v ∈ L') := by
  obtain ⟨L',hb,hl⟩ := S.support_bound M L hL
  exact ⟨L',by omega,hl⟩

def terminalList {V C : Type} (L : List (V ⊕ C)) : List V :=
  L.filterMap (fun a => match a with | .inl v => some v | .inr _ => none)

def componentList {V C : Type} (L : List (V ⊕ C)) : List C :=
  L.filterMap (fun a => match a with | .inl _ => none | .inr c => some c)

theorem partitionList_length {V C : Type} (L : List (V ⊕ C)) :
    (terminalList L).length + (componentList L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a <;> simp [terminalList, componentList] at * <;> omega

def Retirement.weaken {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {b cost : Nat} (r : Retirement H G R b) (hle : b ≤ cost) :
    Retirement H G R cost where
  inside := r.inside
  boundary := r.boundary
  size := Nat.le_trans r.size hle
  inside_active := r.inside_active
  separate := r.separate
  closed := r.closed
  free := r.free
  witness := r.witness
  located := r.located

/-- Composes the two successive model lifts of §4.1, first through stars,
then through the actual components of the host. This proves the factor
(d+1)(3s+2|E(H)|) in the dense alternative, given a list of at most s+|E(H)|
retained quotient-edge witnesses. -/
theorem retirement_from_dense_certificate {V P C Q X : Type} {H : Graph P}
    {G : Graph V} {J : Graph (X ⊕ C)} {K : Graph Q} {R : Region V}
    {d s m : Nat} {E : List ((X ⊕ C) × (X ⊕ C))}
    (anchor : P) (hc : Connected H)
    (p : Pieces (C := C) H G R d)
    (stars : TrimmedStars J K E)
    (M : Model H K) (L : List Q) (hL : M.In (fun i => i ∈ L))
    (hs : L.length ≤ s) (he : E.length ≤ s+m)
    (lift : Model J G) (hlift : lift.In R)
    (root : X → V)
    (terminal : ∀ x v, lift.branch (.inl x) v → v = root x)
    (component : ∀ c v, lift.branch (.inr c) v → p.component c v)
    (terminal_disjoint : ∀ x c, ¬p.component c (root x)) :
    Nonempty (Retirement H G R ((d+1)*(3*s+2*m))) := by
  obtain ⟨L', hsize, hsupport⟩ := stars.paper_count M L hL hs he
  let r := incidenceSupport p anchor hc (M.compose stars.lift) lift hlift root terminal component
    (componentList L') (terminalList L')
    (fun {_} hv => List.mem_filterMap.mpr ⟨_,hsupport hv,rfl⟩)
    (fun {_} hv => List.mem_filterMap.mpr ⟨_,hsupport hv,rfl⟩)
    (by
      rintro v ⟨c,_,hc'⟩ hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact terminal_disjoint x c hc')
  have h₁ := partitionList_length L'
  have h₂ := Nat.mul_le_mul_right d hsize
  have h₃ := Nat.mul_le_mul_right d
    (show (componentList L').length ≤ L'.length by omega)
  refine ⟨r.weaken ?_⟩
  change ((terminalList L').map root).length+(componentList L').length*d ≤ (d+1)*(3*s+2*m)
  rw [List.length_map,Nat.add_mul, Nat.one_mul, Nat.mul_comm d (3*s+2*m)]
  omega

end ErdosPosa
