module
public import ErdosPosa.Polynomial
public import ErdosPosa.GridCopies
public import ErdosPosa.DyadicClusters

@[expose] public section
namespace ErdosPosa

set_option exponentiation.threshold 10000

def ExcludedGridBound (B p : Nat) : Prop :=
  ∀ (s : Nat) (V : Type) (G : Graph V) (R : Region V) (L : List V),
    (∀ v, R v → v ∈ L) → ¬HasModel (grid s) G R →
      Nonempty (TreeDecomposition G R ((B*(s+1))^p))

def productEnum {A B : Type} (L : List A) (M : List B) : List (A×B) :=
  L.flatMap (fun a => M.map (fun b => (a,b)))

theorem mem_productEnum {A B : Type} {L : List A} {M : List B} {a : A} {b : B}
    (ha : a ∈ L) (hb : b ∈ M) : (a,b) ∈ productEnum L M :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem productEnum_length {A B : Type} (L : List A) (M : List B) :
    (productEnum L M).length = L.length*M.length := by
  induction L with
  | nil => simp [productEnum]
  | cons a L ih =>
    unfold productEnum at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    omega

theorem productEnum_nodup {A B : Type} {L : List A} {M : List B}
    (hL : L.Nodup) (hM : M.Nodup) : (productEnum L M).Nodup := by
  induction L with
  | nil => simp [productEnum]
  | cons a L ih =>
    have hn := List.nodup_cons.mp hL
    unfold productEnum at *
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (congrArg Prod.snd e)) hM,ih hn.2,?_⟩
    intro x hx y hy he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy'
    have hac : a = c := congrArg Prod.fst he
    exact hn.1 (hac.symm ▸ hc)

def PolynomialErdosPosa : Prop :=
    ∃ C a : Nat, ∀ (h : Nat) (H : Graph (Fin h)), 0 < h → GridPlanar H →
      ∀ (V : Type) (G : Graph V) (R : Region V) (enum : List V),
      (∀ v, R v → v ∈ enum) → ∀ k : Nat, ¬Nonempty (Packing H G R (k+1)) →
      ∃ Z : List V, Z.length ≤ C*(h+1)^a*k*logBudget k ∧ Cover H G R Z

/-- Checkpoint 3's full reduction and exchange, relative to the three
quoted graph-theoretic inputs and a separately proved dense-witness lemma.
The conclusion uses integer binary logarithms and logs at k=0 cause no issue. -/
theorem erdos_posa_relative_to_dense {B p : Nat} (hB : 0 < B)
    (rst : GridUniversality) (gridBound : ExcludedGridBound B p) (alon : AlonBound)
    (M : Nat → Nat) (hM : PolynomialBound M)
    (dense : ∀ (Q : Type) (b : Nat), 0 < b → SmallDenseWitness Q b (M b)) :
    PolynomialErdosPosa := by
  let f := fun x : Nat => (B*(x+1))^p
  have hf := ((PolynomialBound.of_const B).mul
    (PolynomialBound.identity.add (PolynomialBound.of_const 1))).pow p
  have hx := exchangeCoeff_poly hf (hM.comp hf) (PolynomialBound.identity.pow 2)
  obtain ⟨C,a,hC⟩ := hx
  let coeff h := C*(gridOrder h+1)^a*(p*(B+gridOrder h+3)+2)
                 +2*(B*(gridOrder h+1))^p*h^2
  have hcoeff : PolynomialBound coeff := by
    have cn := gridOrder_poly
    have cn1 := cn.add (PolynomialBound.of_const 1)
    have Cpart := (PolynomialBound.of_const C).mul (cn1.pow a)
    have Mpart := ((PolynomialBound.of_const p).mul
      (((PolynomialBound.of_const B).add cn).add (PolynomialBound.of_const 3))).add
        (PolynomialBound.of_const 2)
    have other := ((PolynomialBound.of_const 2).mul (hf.comp cn)).mul
      (PolynomialBound.identity.pow 2)
    exact (Cpart.mul Mpart).add other
  obtain ⟨C',a',hpoly⟩ := hcoeff
  refine ⟨C',a',?_⟩
  intro h H hh hplan V G R enum hEnum k hk
  obtain ⟨Hgrid⟩ := rst h H hh hplan
  let s := gridSide h
  let j := gridOrder h
  let b := f j
  let w := (B*(j+1)*(k+1))^p
  have hs : 0 < s := by simp [s,gridSide]
  have jpos : 0 < j := Nat.mul_pos hs hs
  have hsj : s ≤ j := Nat.le_mul_of_pos_right s hs
  have hb : 0 < b := Nat.pow_pos (Nat.mul_pos hB (by omega))
  have hw : 0 < w := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos hB (by omega)) (by omega))
  have exgrid (Q : Type) (K : Graph Q) (S : Region Q) (L : List Q)
      (hL : ∀ v, S v → v ∈ L) (hex : ¬HasModel (grid s) K S) :
        Nonempty (TreeDecomposition K S b) := by
    obtain ⟨t⟩ := gridBound s Q K S L hL hex
    have he : B*(s+1) ≤ B*(j+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hsj 1)
    exact ⟨t.widen (Nat.pow_le_pow_left he p)⟩
  have excopy (hex : ¬HasModel (copyGraph (grid s) (k+1)) G R) :
      Nonempty (TreeDecomposition G R w) := by
    have exbig : ¬HasModel (grid (s*(k+1))) G R := by
      intro ⟨Mo,hMo⟩
      let S := copies_in_grid s (k+1)
      exact hex ⟨S.compose Mo,fun {_} hv => hMo (S.compose_subset Mo hv)⟩
    obtain ⟨t⟩ := gridBound (s*(k+1)) V G R enum hEnum exbig
    have he : s*(k+1)+1 ≤ (j+1)*(k+1) := by
      rw [Nat.add_mul,Nat.one_mul]
      have := Nat.mul_le_mul_right (k+1) hsj
      omega
    exact ⟨t.widen (Nat.pow_le_pow_left (by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B he) p)⟩
  let sq := productEnum (List.finRange s) (List.finRange s)
  have sqnd : sq.Nodup := productEnum_nodup (List.nodup_finRange _) (List.nodup_finRange _)
  have sqall : ∀ i : Fin s × Fin s, i ∈ sq :=
    fun i => mem_productEnum (List.mem_finRange i.1) (List.mem_finRange i.2)
  let es := productEnum sq sq
  have hEs : es.length = j^2 := by
    simp [es,sq,productEnum_length,j,gridOrder,s,Nat.pow_succ]
  have retire (S : Region V) (tw : TreeDecomposition G S w)
      (hm : HasModel (grid s) G S) :
      Nonempty (Retirement (grid s) G S (C*(j+1)^a*logBudget w)) := by
    -- The host type can be larger than the active region. For recursive
    -- calls we only need a finite enumeration of S, supplied by its bags.
    let nodes := List.finRange (tw.order+1)
    let activeEnum := nodes.flatMap tw.bag
    have activeMem : ∀ v, S v → v ∈ activeEnum := by
      intro v hv
      obtain ⟨i,hi⟩ := tw.covers hv
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hi⟩
    obtain ⟨d⟩ := checkpoint_retirement sq sqnd sqall es
      (fun {_ _} _ => Or.inl (mem_productEnum (sqall _) (sqall _)))
      (⟨0,hs⟩,⟨0,hs⟩) (grid_connected (2*h)) hb hw activeEnum activeMem tw hm
      (fun Q => dense Q b hb) exgrid
    have bound := exchange_cost_bound b (M b) w es.length
    have hceil : exchangeCoefficient b (M b) es.length ≤ C*(j+1)^a := by
      rw [hEs]
      exact hC j
    exact ⟨d.weaken (Nat.le_trans bound (Nat.mul_le_mul_right _ hceil))⟩
  obtain ⟨Z,hZ,hcov⟩ := planar_polynomial_bound_relative hk Hgrid (Nat.le_refl w)
    (Nat.le_refl b) excopy retire
    (fun S hsub hex => exgrid V G S enum (fun v hv => hEnum v (hsub hv)) hex)
    (fun S t hp => alon h H V G S (List.finRange (t.order+1) |>.flatMap t.bag) b k
      (fun v hv => by
        obtain ⟨i,hi⟩ := t.covers hv
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hi⟩) t hp)
  exact ⟨Z,Nat.le_trans hZ
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hpoly h))),hcov⟩

/-- The full contribution of Checkpoint 3. The only paper inputs left in
the statement are the three previously published results it cites. -/
theorem erdos_posa_checkpoint3 {B p : Nat} (hB : 0 < B)
    (rst : GridUniversality) (gridBound : ExcludedGridBound B p) (alon : AlonBound) :
    PolynomialErdosPosa :=
  erdos_posa_relative_to_dense hB rst gridBound alon denseWitnessPolynomial
    ⟨2^8192+100000,6,fun _ => Nat.le_refl _⟩
    small_dense_witness

/-- The paper's h^a and k log₂(k+1) scales. Using the downward-rounded
integer logarithm only strengthens the real-valued conclusion. -/
def Checkpoint3Statement : Prop :=
  ∃ C a : Nat, 0 < C ∧ 0 < a ∧
    ∀ (h : Nat) (H : Graph (Fin h)), 0 < h → GridPlanar H →
      ∀ (V : Type) (G : Graph V) (R : Region V) (enum : List V),
      (∀ v, R v → v ∈ enum) → ∀ k : Nat, ¬Nonempty (Packing H G R (k+1)) →
      ∃ Z : List V, Z.length ≤ C*h^a*k*(k+1).log2 ∧ Cover H G R Z

theorem erdos_posa_paper_bound {B p : Nat} (hB : 0 < B)
    (rst : GridUniversality) (gridBound : ExcludedGridBound B p) (alon : AlonBound) :
    Checkpoint3Statement := by
  obtain ⟨C,a,proof⟩ := erdos_posa_checkpoint3 hB rst gridBound alon
  let C' := 2*C*2^a+1
  refine ⟨C',a+1,by dsimp [C']; omega,by omega,?_⟩
  intro h H hp hplan V G R enum he k hk
  obtain ⟨Z,hz,hcov⟩ := proof h H hp hplan V G R enum he k hk
  refine ⟨Z,Nat.le_trans hz ?_,hcov⟩
  by_cases hn : k = 0
  · simp [hn]
  · have hl : logBudget k ≤ 2*(k+1).log2 := by
      have hp' := (Nat.le_log2 (show k+1 ≠ 0 by omega)).mpr
        (show 2^1 ≤ k+1 by omega)
      unfold logBudget
      omega
    have hpow : (h+1)^a ≤ 2^a*h^a := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) a
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_right k (Nat.mul_le_mul_left C hpow)) hl
    have inter : C*(2^a*h^a)*k*(2*(k+1).log2) = (2*C*2^a)*h^a*k*(k+1).log2 := by
      ac_rfl
    rw [inter] at hb
    have hh : h^a ≤ h^(a+1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by dsimp [C']; omega) hh)))

end ErdosPosa
