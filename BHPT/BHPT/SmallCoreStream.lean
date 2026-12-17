module
public import BHPT.SmallCoreWedgeDegrees
public import BHPT.SmallCoreLedger

@[expose] public section

/-! Single-slot absorption in an indexed stream. The incoming guest and
the previous occupant pay disjoint original occurrences; every
untouched guest has its exact old image. -/
namespace BHPT.SmallCore

namespace GuestEmbedding

def ident (v : Nat) : Edge.Embedding v v := ⟨id,fun e => e⟩

theorem map_ident (e : Edge v) : Edge.map (ident v) e=e :=
  Edge.canonical_low_high e

def changeCodomain {U V : Tree} (h : U=V) (f : Edge.Embedding v U.order) :
    Edge.Embedding v V.order := h ▸ f

theorem changed_mem {U V : Tree} (h : U=V) (f : Edge.Embedding v U.order) (e : Edge v) :
    Edge.map (changeCodomain h f) e∈V.graph.edges ↔ Edge.map f e∈U.graph.edges := by
  cases h
  rfl

theorem changed_eq {U V : Tree} (h : U=V) (f : Edge.Embedding v U.order)
    (g : Edge.Embedding w U.order) (e : Edge v) (p : Edge w) :
    Edge.map (changeCodomain h f) e = Edge.map (changeCodomain h g) p ↔
      Edge.map f e = Edge.map g p := by
  cases h
  rfl

end GuestEmbedding

abbrev prependGuest (T : Tree) (F : Family m) : Family (m+1) := Fin.cases T F

def Refinement.refl (F : Family m) : Refinement F F where
  target := id
  embed i := GuestEmbedding.ident (F i).order
  edgeInside _ e h := by simpa only [GuestEmbedding.map_ident]
  separate := by
    rintro ⟨i,e⟩ ⟨j,f⟩ _ _ h
    simpa only [id_eq,GuestEmbedding.map_ident] using h

def Refinement.keepFirst {F : Family m} {G : Family k} (S : Refinement F G) (T : Tree) :
    Refinement (prependGuest T F) (prependGuest T G) := by
  let I := prependGuest T F
  let J := prependGuest T G
  let t : Fin (m+1)→Fin (k+1) := Fin.cases 0 (fun i => (S.target i).succ)
  let emb : (i : Fin (m+1)) → Edge.Embedding (I i).order (J (t i)).order :=
    Fin.cases (GuestEmbedding.ident T.order) S.embed
  have each (i : Fin (m+1)) : ∀ e : Edge (I i).order, e∈(I i).graph.edges →
      Edge.map (emb i) e∈(J (t i)).graph.edges := by
    refine Fin.cases ?_ (fun i => ?_) i
    · intro e he
      change Edge T.order at e
      change Edge.map (GuestEmbedding.ident T.order) e∈T.graph.edges
      rw [GuestEmbedding.map_ident]
      exact he
    · exact S.edgeInside i
  have sep (i j : Fin (m+1)) :
      ∀ (e : Edge (I i).order) (f : Edge (I j).order),
      e∈(I i).graph.edges → f∈(I j).graph.edges →
      (Sigma.mk (t i) (Edge.map (emb i) e) : Leaf.Occurrence J) =
        Sigma.mk (t j) (Edge.map (emb j) f) →
      (Sigma.mk i e : Leaf.Occurrence I) = Sigma.mk j f := by
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro e f _ _ eq
      change Edge T.order at e f
      have raw : Edge.map (GuestEmbedding.ident T.order) e =
          Edge.map (GuestEmbedding.ident T.order) f := eq_of_heq (Sigma.mk.inj eq).2
      rw [GuestEmbedding.map_ident,GuestEmbedding.map_ident] at raw
      exact congrArg (fun e => (Sigma.mk (0:Fin (m+1)) e : Leaf.Occurrence I)) raw
    · intro e f _ _ eq
      have hh : (0 : Fin (k+1)) = (S.target j').succ := congrArg Sigma.fst eq
      exact False.elim (Fin.succ_ne_zero _ hh.symm)
    · intro e f _ _ eq
      have hh : (S.target i').succ = (0 : Fin (k+1)) := congrArg Sigma.fst eq
      exact False.elim (Fin.succ_ne_zero _ hh)
    · intro e f he hf eq
      have same : (S.target i').succ = (S.target j').succ := congrArg Sigma.fst eq
      have sides : (Sigma.mk (S.target i') (Edge.map (S.embed i') e) : Leaf.Occurrence G) =
          Sigma.mk (S.target j') (Edge.map (S.embed j') f) :=
        Sigma.ext (Fin.succ_inj.mp same) (Sigma.mk.inj eq).2
      have orig := S.separate (o := (⟨i',e⟩ : Leaf.Occurrence F))
        (p := (⟨j',f⟩ : Leaf.Occurrence F)) (Leaf.occurs_iff.mpr he) (Leaf.occurs_iff.mpr hf) sides
      exact congrArg (fun o : Leaf.Occurrence F =>
        (Sigma.mk o.1.succ o.2 : Leaf.Occurrence I)) orig
  refine ⟨t,emb,each,?_⟩
  rintro ⟨i,e⟩ ⟨j,f⟩ he hf eq
  exact sep i j e f (Leaf.occurs_iff.mp he) (Leaf.occurs_iff.mp hf) eq

def replaceGuest (G : Family k) (j : Fin k) (T : Tree) : Family k :=
  fun i => if i=j then T else G i

theorem replace_same (G : Family k) (j : Fin k) (T : Tree) :
    replaceGuest G j T j=T := by simp [replaceGuest]

theorem replace_other (G : Family k) {i j : Fin k} (T : Tree) (ne : i≠j) :
    replaceGuest G j T i=G i := by simp [replaceGuest,ne]

def absorbFirst (T : Tree) (G : Family k) (j : Fin k)
    (a : Fin T.order) (b : Fin (G j).order) : Family k :=
  replaceGuest G j (wedgeTree T (G j) a b)

private def previousEmbedding (T : Tree) (G : Family k) (j : Fin k)
    (a : Fin T.order) (b : Fin (G j).order) (i : Fin k) :
    Edge.Embedding (G i).order (absorbFirst T G j a b i).order := by
  by_cases h : i=j
  · subst i
    exact GuestEmbedding.changeCodomain
      (replace_same G j (wedgeTree T (G j) a b)).symm (wedgeRight a b)
  · exact GuestEmbedding.changeCodomain
      (replace_other G (wedgeTree T (G j) a b) h).symm (GuestEmbedding.ident _)

private theorem previous_same (T : Tree) (G : Family k) (j : Fin k)
    (a : Fin T.order) (b : Fin (G j).order) :
    previousEmbedding T G j a b j = GuestEmbedding.changeCodomain
      (replace_same G j (wedgeTree T (G j) a b)).symm (wedgeRight a b) := by
  simp [previousEmbedding] <;> rfl

private theorem previous_other (T : Tree) (G : Family k) {i j : Fin k}
    (a : Fin T.order) (b : Fin (G j).order) (ne : i≠j) :
    previousEmbedding T G j a b i = GuestEmbedding.changeCodomain
      (replace_other G (wedgeTree T (G j) a b) ne).symm (GuestEmbedding.ident _) := by
  simp [previousEmbedding,ne] <;> rfl

/-- Actual packing-refinement witness for absorbing the first guest
into any specified old register, not necessarily register zero. -/
def absorb_refinement (T : Tree) (G : Family k) (j : Fin k)
    (a : Fin T.order) (b : Fin (G j).order) :
    Refinement (prependGuest T G) (absorbFirst T G j a b) := by
  let I := prependGuest T G
  let J := absorbFirst T G j a b
  let W := wedgeTree T (G j) a b
  let hj : W=J j := (replace_same G j W).symm
  let into := GuestEmbedding.changeCodomain hj (wedgeLeft ..)
  let t : Fin (k+1)→Fin k := Fin.cases j id
  let emb : (i : Fin (k+1)) → Edge.Embedding (I i).order (J (t i)).order :=
    Fin.cases into (previousEmbedding T G j a b)
  have inside (i : Fin (k+1)) : ∀ e : Edge (I i).order, e∈(I i).graph.edges →
      Edge.map (emb i) e∈(J (t i)).graph.edges := by
    refine Fin.cases ?_ (fun i => ?_) i
    · intro e h
      exact (GuestEmbedding.changed_mem hj _ _).mpr (wedge_left_mem _ _ _ _ _ h)
    · intro e h
      change Edge.map (previousEmbedding T G j a b i) e ∈ (J i).graph.edges
      by_cases eq : i=j
      · subst i
        rw [previous_same]
        exact (GuestEmbedding.changed_mem hj _ _).mpr (wedge_right_mem _ _ _ _ _ h)
      · rw [previous_other _ _ _ _ eq]
        apply (GuestEmbedding.changed_mem _ _ _).mpr
        change Edge (G i).order at e
        rw [GuestEmbedding.map_ident]
        exact h
  have sep (i x : Fin (k+1)) :
      ∀ (e : Edge (I i).order) (f : Edge (I x).order),
      e∈(I i).graph.edges → f∈(I x).graph.edges →
      (Sigma.mk (t i) (Edge.map (emb i) e) : Leaf.Occurrence J) =
        Sigma.mk (t x) (Edge.map (emb x) f) →
      (Sigma.mk i e : Leaf.Occurrence I) = Sigma.mk x f := by
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun x' => ?_) x
    · intro e f _ _ eq
      have he : Edge.map into e = Edge.map into f := eq_of_heq (Sigma.mk.inj eq).2
      exact congrArg (fun e => (Sigma.mk (0:Fin (k+1)) e : Leaf.Occurrence I))
        (Leaf.map_edge_inj into he)
    · intro e f he hf eq
      have eq' : j=x' := congrArg Sigma.fst eq
      subst x'
      have raw : Edge.map into e = Edge.map (previousEmbedding T G j a b j) f :=
        eq_of_heq (Sigma.mk.inj eq).2
      rw [previous_same] at raw
      have edgeEq : Edge.map (wedgeLeft T.order (G j).order) e = Edge.map (wedgeRight a b) f :=
        (GuestEmbedding.changed_eq hj _ _ _ _).mp raw
      have l : Edge.map (wedgeLeft T.order (G j).order) e∈(relabel (wedgeLeft ..) T.graph).edges :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      have r : Edge.map (wedgeRight a b) f∈(relabel (wedgeRight a b) (G j).graph).edges :=
        List.mem_map.mpr ⟨f,hf,rfl⟩
      exact False.elim (wedge_disjoint T.graph (G j).graph a b l (edgeEq.symm ▸ r))
    · intro e f he hf eq
      have eq' : i'=j := congrArg Sigma.fst eq
      subst i'
      have raw : Edge.map into f = Edge.map (previousEmbedding T G j a b j) e :=
        eq_of_heq (Sigma.mk.inj eq.symm).2
      rw [previous_same] at raw
      have edgeEq : Edge.map (wedgeLeft T.order (G j).order) f = Edge.map (wedgeRight a b) e :=
        (GuestEmbedding.changed_eq hj _ _ _ _).mp raw
      have l : Edge.map (wedgeLeft T.order (G j).order) f∈(relabel (wedgeLeft ..) T.graph).edges :=
        List.mem_map.mpr ⟨f,hf,rfl⟩
      have r : Edge.map (wedgeRight a b) e∈(relabel (wedgeRight a b) (G j).graph).edges :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      exact False.elim (wedge_disjoint T.graph (G j).graph a b l (edgeEq.symm ▸ r))
    · intro e f _ _ eq
      have eq' : i'=x' := congrArg Sigma.fst eq
      subst x'
      have raw : Edge.map (previousEmbedding T G j a b i') e =
          Edge.map (previousEmbedding T G j a b i') f := eq_of_heq (Sigma.mk.inj eq).2
      exact congrArg (fun e => (Sigma.mk i'.succ e : Leaf.Occurrence I))
        (Leaf.map_edge_inj (previousEmbedding T G j a b i') raw)
  refine ⟨t,emb,inside,?_⟩
  rintro ⟨i,e⟩ ⟨x,f⟩ he hf eq
  exact sep i x e f (Leaf.occurs_iff.mp he) (Leaf.occurs_iff.mp hf) eq

theorem replace_sum (G : Family k) (j : Fin k) (T : Tree) (val : Tree→Nat)
    (extra : Nat) (eq : val T=extra+val (G j)) :
    Series (fun i => val (replaceGuest G j T i)) =
      extra+Series (fun i => val (G i)) := by
  have h : (fun i => val (replaceGuest G j T i)) =
      fun i => (if j=i then extra else 0)+val (G i) := by
    funext i
    by_cases h : i=j
    · subst i
      simp [replace_same,eq]
    · have ne : j≠i := fun eq => h eq.symm
      simp [replace_other G T h,ne]
  rw [h,series_add,series_point]

end BHPT.SmallCore
