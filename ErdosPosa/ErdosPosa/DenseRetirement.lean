module
public import ErdosPosa.DenseMinor
public import ErdosPosa.SparseModel

@[expose] public section
namespace ErdosPosa

/-- A star quotient, before discarding unnecessary leaves. The domain
can include extra vertices; the quotient fiber regions are disjoint. -/
structure StarQuotient {V Q : Type} (G : Graph V) (K : Graph Q) where
  home : V → Option Q
  center : Q → V
  hasCenter : ∀ i, home (center i) = some i
  star : ∀ {i v}, home v = some i → v = center i ∨ G.adj (center i) v
  realizes : ∀ {i j}, K.adj i j → ∃ u v, home u = some i ∧ home v = some j ∧ G.adj u v

noncomputable def StarQuotient.asModel {V Q : Type} {G : Graph V} {K : Graph Q}
    (S : StarQuotient G K) : Model K G where
  branch i v := S.home v = some i
  inhabit i := ⟨S.center i,S.hasCenter i⟩
  disjoint := fun a b => Option.some.inj (a.symm.trans b)
  connected := by
    intro i u v hu hv
    let B := fun x => S.home x = some i
    have fromCenter : ∀ x, B x → Reach G B (S.center i) x := by
      intro x hx
      rcases S.star hx with he | he
      · subst x
        exact .refl (S.hasCenter i)
      · exact (Reach.refl (S.hasCenter i) : Reach G B (S.center i) (S.center i)).step he hx
    exact (fromCenter u hu).reverse.trans (fromCenter v hv)
  edges := S.realizes

private noncomputable def StarQuotient.witnessPair {V Q : Type} {G : Graph V} {K : Graph Q}
    (S : StarQuotient G K) (a : Q×Q) : V×V := by
  classical
  exact if h : K.adj a.1 a.2 then
    ⟨Classical.choose (S.realizes h),Classical.choose (Classical.choose_spec (S.realizes h))⟩
    else (S.center a.1,S.center a.2)

private theorem StarQuotient.witnessPair_spec {V Q : Type} {G : Graph V} {K : Graph Q}
    (S : StarQuotient G K) {a b : Q} (h : K.adj a b) :
    S.home (S.witnessPair (a,b)).1 = some a ∧
      S.home (S.witnessPair (a,b)).2 = some b ∧
      G.adj (S.witnessPair (a,b)).1 (S.witnessPair (a,b)).2 := by
  classical
  simpa only [StarQuotient.witnessPair, h, dite_true] using
    Classical.choose_spec (Classical.choose_spec (S.realizes h))

theorem StarQuotient.lift_small_model {V Q P : Type} {G : Graph V} {K : Graph Q}
    {H : Graph P} (S : StarQuotient G K) (M : Model H K)
    (L : List Q) (hL : M.In (fun i => i ∈ L))
    (ps : List P) (hps : ps.Nodup) (allP : ∀ i, i ∈ ps)
    (pairs : List (P×P)) (hPairs : ∀ {i j}, H.adj i j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs) :
    ∃ T : Model H G, ∃ Z : List V, T.In (fun v => v ∈ Z) ∧
      Z.length ≤ 3*L.length+2*pairs.length ∧ T.In S.asModel.support := by
  obtain ⟨E, hE, M', hM'⟩ := sparse_model M L hL ps hps allP pairs hPairs
  let Fs := E.map S.witnessPair
  let Lift : Model (keepEdges K E) G :=
    { branch := fun i v => S.home v = some i ∧ (v = S.center i ∨ v ∈ ends Fs)
      inhabit := fun i => ⟨S.center i,S.hasCenter i,Or.inl rfl⟩
      disjoint := fun x y => Option.some.inj (x.1.symm.trans y.1)
      connected := by
        intro i u v hu hv
        let B := fun x => S.home x = some i ∧ (x = S.center i ∨ x ∈ ends Fs)
        have fromCenter : ∀ x, B x → Reach G B (S.center i) x := by
          intro x hx
          rcases S.star hx.1 with he | he
          · subst x
            exact .refl hx
          · exact (Reach.refl ⟨S.hasCenter i,Or.inl rfl⟩ : Reach G B (S.center i) (S.center i))
              |>.step he hx
        exact (fromCenter u hu).reverse.trans (fromCenter v hv)
      edges := by
        intro i j h
        have incl a (ha : a ∈ E) : S.witnessPair a ∈ Fs := List.mem_map_of_mem ha
        rcases h.2 with h₁ | h₁
        · have hspec := S.witnessPair_spec h.1
          exact ⟨_,_,⟨hspec.1,Or.inr (List.mem_flatMap.mpr ⟨_,incl _ h₁,by simp⟩)⟩,
            ⟨hspec.2.1,Or.inr (List.mem_flatMap.mpr ⟨_,incl _ h₁,by simp⟩)⟩,hspec.2.2⟩
        · have hspec := S.witnessPair_spec (K.symm h.1)
          exact ⟨_,_,⟨hspec.2.1,Or.inr (List.mem_flatMap.mpr ⟨_,incl _ h₁,by simp⟩)⟩,
            ⟨hspec.1,Or.inr (List.mem_flatMap.mpr ⟨_,incl _ h₁,by simp⟩)⟩,G.symm hspec.2.2⟩ }
  let Z := L.map S.center ++ ends Fs
  refine ⟨M'.compose Lift,Z,?_,?_,?_⟩
  · rintro v ⟨i,j,hij,_,hv⟩
    rcases hv with he | he
    · have hi : M.branch i j := by rwa [← hM']
      exact List.mem_append_left _ (List.mem_map.mpr ⟨j,hL ⟨i,hi⟩,he.symm⟩)
    · exact List.mem_append_right _ he
  · simp only [Z,Fs,List.length_append,List.length_map,ends_length]
    omega
  · rintro v ⟨i,j,_,hj,_⟩
    exact ⟨j,hj⟩

/-- The dense alternative of §4.1. The quotient K may be any subgraph of a
star minor of the incidence graph: its only role is to furnish the quotient
edge witnesses. The width estimate descends from G, not from the order of K. -/
theorem dense_alternative {V P C Q X : Type} {H : Graph P}
    {G : Graph V} {J : Graph (X ⊕ C)} {K : Graph Q} {R : Region V}
    {b d w M : Nat}
    (anchor : P) (hc : Connected H)
    (Pcs : Pieces (C := C) H G R d)
    (lift : Model J G) (hlift : lift.In R)
    (root : X → V)
    (terminal : ∀ x v, lift.branch (.inl x) v → v = root x)
    (component : ∀ c v, lift.branch (.inr c) v → Pcs.component c v)
    (terminal_disjoint : ∀ x c, ¬Pcs.component c (root x))
    (S : StarQuotient J K) (tw : TreeDecomposition G R w)
    (xs : List Q) (hnd : xs.Nodup) (hw : 0 < w) (hn : 0 < xs.length)
    (hdense : (2*(6*b))*xs.length ≤ arcCount K xs)
    (denseWitness : SmallDenseWitness Q b M)
    (excluded : ∀ (A : Region Q) (L : List Q), (∀ v, A v → v ∈ L) → (¬HasModel H K A) → Nonempty (TreeDecomposition K A b))
    (ps : List P) (hps : ps.Nodup) (allP : ∀ i, i ∈ ps)
    (pairs : List (P×P)) (hPairs : ∀ {i j}, H.adj i j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs) :
    Nonempty (Retirement H G R ((d+1)*(3*(M*logBudget (12*w))+2*pairs.length))) := by
  let twK := tw.minor (S.asModel.compose lift) (fun {_} hv =>
    hlift (S.asModel.compose_subset lift hv))
  obtain ⟨Y,_,hY,Mo,hMo⟩ := small_model_from_very_dense denseWitness excluded
    (twK.restrict (fun {_} _ => trivial)) hnd hw hn hdense
  obtain ⟨T,L,hL,hsize,_⟩ := S.lift_small_model Mo Y hMo ps hps allP pairs hPairs
  let r := incidenceSupport Pcs anchor hc T lift hlift root terminal component
    (componentList L) (terminalList L)
    (fun {_} hv => List.mem_filterMap.mpr ⟨_,hL hv,rfl⟩)
    (fun {_} hv => List.mem_filterMap.mpr ⟨_,hL hv,rfl⟩)
    (by
      rintro v ⟨c,_,hc'⟩ hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact terminal_disjoint x c hc')
  let sz := 3*(M*logBudget (12*w))+2*pairs.length
  have h₁ := partitionList_length L
  have hLsz : L.length ≤ sz := by dsimp [sz]; omega
  have h₂ := Nat.mul_le_mul_right d hLsz
  have h₃ := Nat.mul_le_mul_right d
    (show (componentList L).length ≤ L.length by omega)
  refine ⟨r.weaken ?_⟩
  change ((terminalList L).map root).length+(componentList L).length*d ≤ (d+1)*sz
  rw [List.length_map,Nat.add_mul,Nat.one_mul,Nat.mul_comm d sz]
  omega

end ErdosPosa
