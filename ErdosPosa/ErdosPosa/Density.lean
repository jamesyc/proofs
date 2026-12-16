module
public import ErdosPosa.Localization
public import ErdosPosa.Expansion

@[expose] public section
namespace ErdosPosa

private def allSublists {V : Type} : List V → List (List V)
  | [] => [[]]
  | v :: xs =>
    let ss := allSublists xs
    ss ++ ss.map (v :: ·)

private theorem mem_allSublists {V : Type} {xs ys : List V} :
    ys ∈ allSublists xs ↔ ys.Sublist xs := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil =>
      simp [allSublists] at h
      subst ys
      exact .slnil
    | cons v xs ih =>
      change ys ∈ allSublists xs ++ (allSublists xs).map (v :: ·) at h
      rcases List.mem_append.mp h with ha | hb
      · exact (ih ha).cons v
      · obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp hb
        exact (ih hz).cons_cons v
  · intro h
    induction h with
    | slnil => simp [allSublists]
    | cons v _ ih => exact List.mem_append_left _ ih
    | cons_cons v _ ih =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

private theorem ratio_trans {a b c x y z : Nat} (hy : 0 < y)
    (h₁ : a*y ≤ b*x) (h₂ : b*z ≤ c*y) :
    a*z ≤ c*x := by
  have h₁' := Nat.mul_le_mul_right z h₁
  have h₂' := Nat.mul_le_mul_right x h₂
  have hmain : (a*z)*y ≤ (c*x)*y := calc
    (a*z)*y = (a*y)*z := by ac_rfl
    _ ≤ (b*x)*z := h₁'
    _ = (b*z)*x := by ac_rfl
    _ ≤ (c*y)*x := h₂'
    _ = (c*x)*y := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmain hy

private theorem max_ratio {A : Type} (num den : A → Nat) (xs : List A)
    (hn : xs ≠ []) (hpos : ∀ x ∈ xs, 0 < den x) :
    ∃ a ∈ xs, ∀ b ∈ xs, num b * den a ≤ num a * den b := by
  induction xs with
  | nil => exact False.elim (hn rfl)
  | cons x xs ih =>
    by_cases ht : xs = []
    · subst xs
      refine ⟨x,by simp,fun b hb => ?_⟩
      simp at hb
      subst b
      exact Nat.le_refl _
    · obtain ⟨y,hy,hmax⟩ := ih ht (fun z hz => hpos z (by simp [hz]))
      by_cases hxy : num x * den y ≤ num y * den x
      · refine ⟨y,by simp [hy],fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hmax z hz
      · refine ⟨x,by simp,fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Nat.le_refl _
        · exact ratio_trans (hpos y (by simp [hy])) (hmax z hz) (by omega)

/-- The density-penalty maximizer used at the start of Section 2.
Ratios are compared exactly after cross multiplication. -/
theorem induced_density_optimizer {V : Type} (G : Graph V) (xs : List V)
    (penalty : Nat → Nat) (hp : ∀ m, 0 < penalty m)
    (hn : 0 < xs.length) :
    ∃ F : List V, F.Sublist xs ∧ 0 < F.length ∧
      ∀ U : List V, U.Sublist xs → 0 < U.length →
        arcCount G U * (F.length * penalty F.length) ≤
          arcCount G F * (U.length * penalty U.length) := by
  let candidates := selectVertices (fun L : List V => 0 < L.length) (allSublists xs)
  have hcan (L : List V) :
      L ∈ candidates ↔ L.Sublist xs ∧ 0 < L.length :=
    mem_selectVertices.trans (and_congr_left' mem_allSublists)
  have hc : candidates ≠ [] := by
    intro he
    have h := (hcan xs).mpr ⟨.refl _,hn⟩
    simp [he] at h
  obtain ⟨F,hF,hmax⟩ := max_ratio (arcCount G) (fun L => L.length * penalty L.length)
    candidates hc (fun L hL => Nat.mul_pos ((hcan L).mp hL).2 (hp _))
  exact ⟨F,(hcan F).mp hF |>.1,(hcan F).mp hF |>.2,fun U hU hpos =>
    hmax U ((hcan U).mpr ⟨hU,hpos⟩)⟩

/-- The closed neighborhood of S within the induced vertex list F. -/
noncomputable def closedNbd {V : Type} (G : Graph V) (F S : List V) : List V :=
  selectVertices (fun v => v ∈ S ∨ ∃ u ∈ S, G.adj u v) F

/-- List of vertices outside S, within the induced vertex list F. -/
noncomputable def remVertices {V : Type} (F S : List V) : List V :=
  selectVertices (fun v => v ∉ S) F

theorem closedNbd_sublist {V : Type} (G : Graph V) (F S : List V) :
    (closedNbd G F S).Sublist F := selectVertices_sublist _ _

theorem remVertices_sublist {V : Type} (F S : List V) :
    (remVertices F S).Sublist F := selectVertices_sublist _ _

theorem arcCount_closedNbd_cover {V : Type} (G : Graph V) (F S : List V)
    (nd : F.Nodup) :
    arcCount G F ≤ arcCount G (closedNbd G F S) + arcCount G (remVertices F S) := by
  classical
  have h : graphArcs G F ⊆ graphArcs G (closedNbd G F S) ++ graphArcs G (remVertices F S) := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv,he⟩ := mem_graphArcs.mp h
    by_cases huS : u ∈ S
    · exact List.mem_append_left _ (mem_graphArcs.mpr
        ⟨mem_selectVertices.mpr ⟨hu,.inl huS⟩,
         mem_selectVertices.mpr ⟨hv,.inr ⟨u,huS,he⟩⟩,he⟩)
    · by_cases hvS : v ∈ S
      · exact List.mem_append_left _ (mem_graphArcs.mpr
          ⟨mem_selectVertices.mpr ⟨hu,.inr ⟨v,hvS,G.symm he⟩⟩,
           mem_selectVertices.mpr ⟨hv,.inl hvS⟩,he⟩)
      · exact List.mem_append_right _ (mem_graphArcs.mpr
          ⟨mem_selectVertices.mpr ⟨hu,huS⟩,mem_selectVertices.mpr ⟨hv,hvS⟩,he⟩)
  simpa only [arcCount, List.length_append] using (graphArcs_nodup nd).length_le_of_subset h

theorem remVertices_order {V : Type} {F S : List V} (hnd : F.Nodup)
    (hS : S.Sublist F) : (remVertices F S).length = F.length - S.length := by
  classical
  let within := selectVertices (fun v => v ∈ S) F
  have he : within.length = S.length := by
    apply Nat.le_antisymm
    · exact ((selectVertices_sublist _ _).nodup hnd).length_le_of_subset
        (fun _ hv => (mem_selectVertices.mp hv).2)
    · exact (hS.nodup hnd).length_le_of_subset
        (fun _ hv => mem_selectVertices.mpr ⟨hS.subset hv,hv⟩)
  have h := selectVertices_length_partition (xs := F) (P := fun v => v ∈ S)
    (Q := fun v => v ∉ S) (fun _ _ => Classical.em _) (fun _ _ h => h.2 h.1)
  change within.length + (remVertices F S).length = F.length at h
  omega

theorem closedNbd_order_ge {V : Type} {G : Graph V} {F S : List V}
    (hnd : F.Nodup) (hS : S.Sublist F) :
    S.length ≤ (closedNbd G F S).length :=
  (hS.nodup hnd).length_le_of_subset (fun _ hv =>
    mem_selectVertices.mpr ⟨hS.subset hv,.inl hv⟩)

/-- The density information from an optimizer beats the numerical score
penalty by exactly the closed-neighborhood expansion inequality. -/
theorem density_optimizer_neighborhood {V : Type} {G : Graph V} {F S : List V}
    {penalty : Nat → Nat} (hpos : ∀ n, 0 < penalty n) (hmono : ∀ {a b}, a ≤ b → penalty a ≤ penalty b)
    (hnd : F.Nodup) (hS : S.Sublist F) (hs : 0 < S.length)
    (he : 0 < arcCount G F) (hrest : S.length < F.length)
    (hopt : ∀ U : List V, U.Sublist F → 0 < U.length →
      arcCount G U * (F.length * penalty F.length) ≤
        arcCount G F * (U.length * penalty U.length)) :
    S.length * (penalty F.length - penalty (closedNbd G F S).length) ≤
      ((closedNbd G F S).length - S.length) * penalty (closedNbd G F S).length := by
  let R := remVertices F S
  let B := closedNbd G F S
  have hrs : R.Sublist F := remVertices_sublist _ _
  have hbs : B.Sublist F := closedNbd_sublist _ _ _
  have hbl : S.length ≤ B.length := closedNbd_order_ge hnd hS
  have hrl : R.length = F.length - S.length := remVertices_order hnd hS
  have hopen := hopt R hrs (by omega)
  have hcl := hopt B hbs (by omega)
  have hscoreR := Nat.mul_le_mul_left (arcCount G F * R.length) (hmono hrs.length_le)
  have hratio : arcCount G R * F.length ≤ arcCount G F * R.length := by
    apply Nat.le_of_mul_le_mul_right _ (hpos F.length)
    rw [Nat.mul_assoc]
    exact Nat.le_trans hopen (by simpa only [Nat.mul_assoc] using hscoreR)
  apply expansion_from_score hS.length_le hbl (hmono hbs.length_le) he
    (arcCount_closedNbd_cover G F S hnd)
  · simpa only [hrl] using hratio
  · simpa only [Nat.mul_assoc] using hcl

/-- Once a penalty gap is verified numerically, the vertex-neighborhood
bound follows from the graph-level optimizer without further assumptions. -/
theorem density_optimizer_expansion {V : Type} {G : Graph V} {F S : List V}
    {penalty : Nat → Nat} {p q : Nat}
    (hpos : ∀ n, 0 < penalty n) (hmono : ∀ {a b}, a ≤ b → penalty a ≤ penalty b)
    (hnd : F.Nodup) (hS : S.Sublist F) (hs : 0 < S.length)
    (he : 0 < arcCount G F) (hrest : S.length < F.length)
    (hopt : ∀ U : List V, U.Sublist F → 0 < U.length →
      arcCount G U * (F.length * penalty F.length) ≤
        arcCount G F * (U.length * penalty U.length))
    (hgap : p * penalty (closedNbd G F S).length ≤
      q * (penalty F.length - penalty (closedNbd G F S).length)) :
    p * S.length ≤ q * ((closedNbd G F S).length - S.length) := by
  have ha := Nat.mul_le_mul_left S.length hgap
  have hb := Nat.mul_le_mul_left q
    (density_optimizer_neighborhood hpos hmono hnd hS hs he hrest hopt)
  let b := (closedNbd G F S).length
  have hc : (p*S.length)*penalty b ≤ (q*(b-S.length))*penalty b := calc
    _ = S.length * (p * penalty b) := by ac_rfl
    _ ≤ S.length * (q * (penalty F.length - penalty b)) := ha
    _ = q * (S.length * (penalty F.length - penalty b)) := by ac_rfl
    _ ≤ q * ((b-S.length) * penalty b) := hb
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hc (hpos b)


/-- A product divisible by all positive integers up to its argument.
It clears denominators in the dyadic score without real arithmetic. -/
def densityProduct : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * densityProduct n

theorem densityProduct_pos (n : Nat) : 0 < densityProduct n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem dvd_densityProduct {k n : Nat} (hk : 0 < k) (hle : k ≤ n) :
    k ∣ densityProduct n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change k ∣ (n+1)*densityProduct n
    by_cases he : k = n+1
    · subst k
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def densityScale (J : Nat) : Nat := J * densityProduct (J+1)

/-- The integer multiple of 2 + j/J - 1/(j+1). Clipping above J
makes the score global and monotone; at relevant orders no clipping occurs. -/
def dyadicCost (J j : Nat) : Nat :=
  let a := min j J
  2*densityScale J + a*densityProduct (J+1) - densityScale J / (a+1)

def logarithmicPenalty (J n : Nat) : Nat := dyadicCost J (Nat.log2 n)

theorem dyadicCost_bounds (J j : Nat) :
    densityScale J ≤ dyadicCost J j ∧ dyadicCost J j ≤ 3*densityScale J := by
  have hlo := Nat.div_le_self (densityScale J) (min j J+1)
  have hhi := Nat.mul_le_mul_right (densityProduct (J+1)) (show min j J ≤ J by omega)
  change min j J * densityProduct (J+1) ≤ densityScale J at hhi
  change densityScale J ≤ 2*densityScale J + min j J * densityProduct (J+1) -
    densityScale J / (min j J+1) ∧
    2*densityScale J + min j J * densityProduct (J+1) -
      densityScale J / (min j J+1) ≤ 3*densityScale J
  constructor
  · omega
  · calc
      _ ≤ 2*densityScale J + min j J * densityProduct (J+1) := Nat.sub_le _ _
      _ ≤ 2*densityScale J + densityScale J := Nat.add_le_add_left hhi _
      _ = 3*densityScale J := by omega

theorem dyadicCost_mono {J i j : Nat} (hij : i ≤ j) :
    dyadicCost J i ≤ dyadicCost J j := by
  have hmin : min i J ≤ min j J := by omega
  have hlow := Nat.mul_le_mul_right (densityProduct (J+1)) hmin
  have hhigh := Nat.div_le_div_left (a := densityScale J)
    (show min i J+1 ≤ min j J+1 by omega) (by omega)
  change 2*densityScale J + min i J * densityProduct (J+1) - densityScale J / (min i J+1) ≤
    2*densityScale J + min j J * densityProduct (J+1) - densityScale J / (min j J+1)
  omega

theorem log2_mono_for_density {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) hab)

theorem logarithmicPenalty_pos {J : Nat} (hJ : 0 < J) (n : Nat) :
    0 < logarithmicPenalty J n :=
  Nat.lt_of_lt_of_le (Nat.mul_pos hJ (densityProduct_pos _)) (dyadicCost_bounds _ _).1

theorem logarithmicPenalty_mono {J a b : Nat} (h : a ≤ b) :
    logarithmicPenalty J a ≤ logarithmicPenalty J b :=
  dyadicCost_mono (log2_mono_for_density h)

theorem dyadicCost_gap {J i j : Nat} (hij : i ≤ j) (hjJ : j ≤ J) (hj : 0 < j)
    (hgap : j ≤ 128*(j-i)) :
    j * dyadicCost J i ≤ (384*J)*(dyadicCost J j - dyadicCost J i) ∧
    dyadicCost J i ≤ (768*(j+1))*(dyadicCost J j - dyadicCost J i) := by
  let P := densityProduct (J+1)
  let L := densityScale J
  let u := L / (i+1)
  let v := L / (j+1)
  let gap := dyadicCost J j - dyadicCost J i
  have hl : L = J*P := rfl
  have hiJ : i ≤ J := Nat.le_trans hij hjJ
  have hU : u*(i+1) = L := Nat.div_mul_cancel
    (Nat.dvd_trans (dvd_densityProduct (Nat.zero_lt_succ _) (by omega)) (Nat.dvd_mul_left _ _))
  have hV : v*(j+1) = L := Nat.div_mul_cancel
    (Nat.dvd_trans (dvd_densityProduct (Nat.zero_lt_succ _) (by omega)) (Nat.dvd_mul_left _ _))
  have hlin : (j-i)*P+i*P = j*P := by rw [← Nat.add_mul]; congr 1; omega
  have hun : u ≤ L := Nat.div_le_self _ _
  have hvn : v ≤ u := Nat.div_le_div_left (by omega) (Nat.zero_lt_succ _)
  have he : gap = (j-i)*P + (u-v) := by
    change dyadicCost J j - dyadicCost J i = _
    rw [dyadicCost, dyadicCost, Nat.min_eq_left hjJ, Nat.min_eq_left hiJ]
    change (2*L+j*P-v) - (2*L+i*P-u) = _
    omega
  have hreci : (u-v)*(i+1) = v*(j-i) := by
    rw [show j-i=(j+1)-(i+1) by omega, Nat.mul_sub_right_distrib, hU,
      Nat.mul_sub_left_distrib, hV]
  constructor
  · calc
      _ ≤ j*(3*L) := Nat.mul_le_mul_left _ (dyadicCost_bounds J i).2
      _ = (3*j*J)*P := by rw [hl]; ac_rfl
      _ ≤ (384*(j-i)*J)*P :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (384*J)*((j-i)*P) := by
        simp only [Nat.mul_assoc]
        ac_rfl
      _ ≤ (384*J)*gap := Nat.mul_le_mul_left _ (by omega)
  · have hwide : j+1 ≤ 256*(j-i) := by omega
    calc
      _ ≤ 3*L := (dyadicCost_bounds J i).2
      _ = 3*(v*(j+1)) := by rw [hV]
      _ ≤ 3*(v*(256*(j-i))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwide)
      _ = 768*(v*(j-i)) := by
        rw [show 768 = 3*256 by decide]
        ac_rfl
      _ = 768*((u-v)*(i+1)) := by rw [hreci]
      _ ≤ 768*(gap*(j+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = (768*(j+1))*gap := by ac_rfl

/-- The dyadic optimizer keeps at least one third of the unpenalized
average degree, with a positive penalty and no real-valued arithmetic. -/
theorem logarithmic_density_optimizer {V : Type} (G : Graph V) (xs : List V)
    (hn : 0 < xs.length) {r : Nat} (hdense : (6*r)*xs.length ≤ arcCount G xs) :
    ∃ F : List V, F.Sublist xs ∧ 0 < F.length ∧ (2*r)*F.length ≤ arcCount G F ∧
      ∀ U : List V, U.Sublist F → 0 < U.length →
        arcCount G U * (F.length * logarithmicPenalty (Nat.log2 xs.length+1) F.length) ≤
          arcCount G F * (U.length * logarithmicPenalty (Nat.log2 xs.length+1) U.length) := by
  let J := Nat.log2 xs.length+1
  let p := logarithmicPenalty J
  obtain ⟨F,hF,hFn,hmax⟩ := induced_density_optimizer G xs p (logarithmicPenalty_pos (by
    change 0 < Nat.log2 xs.length+1
    omega)) hn
  refine ⟨F,hF,hFn,?_ ,fun U hU hu => hmax U (hU.trans hF) hu⟩
  have hx := hmax xs (.refl _) hn
  have hpen : p xs.length ≤ 3 * p F.length := by
    exact Nat.le_trans (dyadicCost_bounds J (Nat.log2 xs.length)).2
      (Nat.mul_le_mul_left _ (dyadicCost_bounds J (Nat.log2 F.length)).1)
  have hcalc : ((2*r)*F.length)*(xs.length*p F.length) ≤
      arcCount G F * (xs.length*p F.length) := by
    have hchain : (((2*r)*F.length)*(xs.length*p F.length))*3 ≤
        (arcCount G F * (xs.length*p F.length))*3 := calc
      _ = ((6*r)*xs.length)*(F.length*p F.length) := by
        rw [show 6 = 3*2 by decide]
        ac_rfl
      _ ≤ arcCount G xs * (F.length*p F.length) := Nat.mul_le_mul_right _ hdense
      _ ≤ arcCount G F * (xs.length*p xs.length) := hx
      _ ≤ arcCount G F * (xs.length*(3*p F.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpen)
      _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hchain (by decide)
  exact Nat.le_of_mul_le_mul_right hcalc
    (Nat.mul_pos hn (logarithmicPenalty_pos (by change 0 < Nat.log2 xs.length+1; omega) _))

/-- Dyadic form of the two simultaneous bounds on the expansion rate in
Section 2. The first permits radius O(log N); the second also bounds the
radius in terms of the optimizer's order rather than the original order. -/
theorem dyadic_optimizer_expands {V : Type} {G : Graph V} {F S : List V} {J : Nat}
    (hnd : F.Nodup) (hS : S.Sublist F) (hs : 0 < S.length)
    (he : 0 < arcCount G F) (hj : 128 ≤ Nat.log2 F.length) (hjJ : Nat.log2 F.length ≤ J)
    (hsmax : S.length ≤ 2^((63*Nat.log2 F.length)/64))
    (hopt : ∀ U : List V, U.Sublist F → 0 < U.length →
      arcCount G U * (F.length * logarithmicPenalty J F.length) ≤
        arcCount G F * (U.length * logarithmicPenalty J U.length)) :
    Nat.log2 F.length * S.length ≤ (384*J)*((closedNbd G F S).length-S.length) ∧
    S.length ≤ (768*(Nat.log2 F.length+1))*((closedNbd G F S).length-S.length) := by
  let j := Nat.log2 F.length
  let i := Nat.log2 (closedNbd G F S).length
  let b := (closedNbd G F S).length
  let p := logarithmicPenalty J
  change 128 ≤ j at hj
  change j ≤ J at hjJ
  change S.length ≤ 2^((63*j)/64) at hsmax
  have hJ : 0 < J := by omega
  have hB : S.length ≤ b := closedNbd_order_ge hnd hS
  by_cases hbig : 2*S.length ≤ b
  · have hns : S.length ≤ b-S.length := by omega
    constructor
    · exact Nat.mul_le_mul (by omega) hns
    · exact Nat.le_trans hns (Nat.le_mul_of_pos_left _ (by omega))
  · have hFne : F.length ≠ 0 := by
      have h := hS.length_le
      omega
    have hpow := (Nat.le_log2 hFne).mp (show j ≤ Nat.log2 F.length from Nat.le_refl _)
    have hpowlt : 2^((63*j)/64) < 2^j := Nat.pow_lt_pow_right (by decide) (by omega)
    have hrest : S.length < F.length := by omega
    have hmaxB : b ≤ 2^((63*j)/64+1) := by
      have hh := Nat.mul_le_mul_left 2 hsmax
      rw [Nat.pow_succ]
      rw [Nat.mul_comm] at hh
      omega
    have hBne : b ≠ 0 := by omega
    have hiv : i ≤ (63*j)/64+1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.log2_lt hBne).mpr
      exact Nat.lt_of_le_of_lt hmaxB (Nat.pow_lt_pow_right (by decide) (by omega))
    have hij : i ≤ j := log2_mono_for_density (closedNbd_sublist G F S).length_le
    have hh : j ≤ 128*(j-i) := by omega
    obtain ⟨hlin,hrec⟩ := dyadicCost_gap hij hjJ (by omega) hh
    change p b ≤ (768*(j+1))*(p F.length - p b) at hrec
    have hlo : ∀ n, 0 < p n := logarithmicPenalty_pos hJ
    have hmono : ∀ {a b}, a ≤ b → p a ≤ p b := logarithmicPenalty_mono
    exact ⟨density_optimizer_expansion hlo hmono hnd hS hs he hrest hopt hlin,
      by simpa only [Nat.one_mul] using
        density_optimizer_expansion hlo hmono hnd hS hs he hrest hopt
          (p := 1) (q := 768*(j+1)) (by rw [Nat.one_mul]; exact hrec)⟩


private theorem linear_growth {size : Nat → Nat} {p q start n : Nat}
    (hq : 0 < q)
    (grow : ∀ i < n, (q+p)*size (start+i) ≤ q*size (start+(i+1))) :
    q*size start + (n*p)*size start ≤ q*size (start+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => grow i (by omega))
    have hmono : size start ≤ size (start+n) :=
      Nat.le_of_mul_le_mul_left (by omega) hq
    have hadd := Nat.mul_le_mul_left p hmono
    have hnow := grow n (Nat.lt_succ_self _)
    rw [Nat.add_mul] at hnow
    rw [show (n+1)*p = n*p+p by rw [Nat.add_mul, Nat.one_mul], Nat.add_mul]
    omega

/-- A block of at least q/p steps doubles the lower bound on the ball
size, until the expansion applies no longer. -/
theorem block_growth_exceeds {size : Nat → Nat} {p q B K limit : Nat}
    (hq : 0 < q) (hB : q ≤ B*p) (hstart : 0 < size 0)
    (hlimit : limit < 2^K)
    (grow : ∀ i < B*K, size i ≤ limit → (q+p)*size i ≤ q*size (i+1)) :
    ∃ i ≤ B*K, limit < size i := by
  classical
  by_cases hy : ∃ i ≤ B*K, limit < size i
  · exact hy
  have step (i : Nat) (hi : i < B*K) : (q+p)*size i ≤ q*size (i+1) :=
    grow i hi (by
      by_cases ho : limit < size i
      · exact False.elim (hy ⟨i,by omega,ho⟩)
      · omega)
  have doubling (k : Nat) (hk : k ≤ K) : 2^k * size 0 ≤ size (B*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hb := linear_growth (size := size) (p := p) (q := q) (start := B*k) (n := B)
        hq (fun i hi => by
          have hle := Nat.mul_le_mul_left B hk
          rw [Nat.mul_add, Nat.mul_one] at hle
          simpa only [Nat.add_assoc] using step (B*k+i) (by omega))
      have hBM : q*size (B*k) ≤ (B*p)*size (B*k) := Nat.mul_le_mul_right _ hB
      have hm : q*(2*size (B*k)) ≤ q*size (B*k+B) := by
        rw [Nat.mul_comm 2, Nat.mul_two, Nat.mul_add]
        omega
      have hdouble := Nat.le_of_mul_le_mul_left hm hq
      rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih (by omega))) hdouble
  have hsmall : size (B*K) ≤ limit := by
    by_cases ho : limit < size (B*K)
    · exact False.elim (hy ⟨_,Nat.le_refl _,ho⟩)
    · omega
  have hlower := doubling K (Nat.le_refl _)
  have hmore : 2^K ≤ 2^K * size 0 := Nat.le_mul_of_pos_right _ hstart
  omega

def globalGrowthBlock (J j : Nat) := (768*J)/j+1
def localGrowthBlock (j : Nat) := 1536*(j+1)

/-- Taking the better of the dyadic expansion estimates gives a radius
of both O(J) and O(j²). -/
def dyadicGrowthRadius (J j : Nat) :=
  min (globalGrowthBlock J j) (localGrowthBlock j) * (j+1)

theorem dyadicGrowthRadius_bounds {J j : Nat} (hj : 0 < j) (hjJ : j ≤ J) :
    dyadicGrowthRadius J j ≤ 1538*J ∧ dyadicGrowthRadius J j ≤ 1536*(j+1)^2 := by
  have hleft : dyadicGrowthRadius J j ≤ (globalGrowthBlock J j)*(j+1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hright : dyadicGrowthRadius J j ≤ (localGrowthBlock j)*(j+1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hb : (globalGrowthBlock J j)*j ≤ 768*J+j := by
    have h := Nat.div_mul_le_self (768*J) j
    unfold globalGrowthBlock
    rw [Nat.add_mul, Nat.one_mul]
    omega
  constructor
  · calc
      _ ≤ (globalGrowthBlock J j)*(j+1) := hleft
      _ ≤ (globalGrowthBlock J j)*(2*j) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 2*((globalGrowthBlock J j)*j) := by ac_rfl
      _ ≤ 2*(768*J+j) := Nat.mul_le_mul_left _ hb
      _ ≤ 1538*J := by omega
  · simpa [localGrowthBlock, Nat.pow_two, Nat.mul_assoc] using hright

/-- Integer radius estimate for robust growth. Each inequality is only
required when its block length is the smaller one. -/
theorem dyadic_growth_exceeds {size : Nat → Nat} {J j : Nat}
    (hj : 0 < j) (hjJ : j ≤ J) (hstart : 0 < size 0)
    (growGlobal : globalGrowthBlock J j ≤ localGrowthBlock j →
      ∀ i < dyadicGrowthRadius J j, size i ≤ 2^((63*j)/64) →
        (768*J+j)*size i ≤ (768*J)*size (i+1))
    (growLocal : localGrowthBlock j ≤ globalGrowthBlock J j →
      ∀ i < dyadicGrowthRadius J j, size i ≤ 2^((63*j)/64) →
        (localGrowthBlock j+1)*size i ≤ localGrowthBlock j * size (i+1)) :
    ∃ i ≤ dyadicGrowthRadius J j, 2^((63*j)/64) < size i := by
  have hlim : 2^((63*j)/64) < 2^(j+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  by_cases h : globalGrowthBlock J j ≤ localGrowthBlock j
  · have hr : dyadicGrowthRadius J j = globalGrowthBlock J j * (j+1) := by
      simp [dyadicGrowthRadius, Nat.min_eq_left h]
    rw [hr]
    have hcap : 768*J ≤ globalGrowthBlock J j * j :=
      Nat.le_of_lt (by simpa only [globalGrowthBlock, Nat.mul_comm j]
        using Nat.lt_mul_div_succ (768*J) hj)
    exact block_growth_exceeds (p := j) (q := 768*J) (B := globalGrowthBlock J j)
      (K := j+1) (by omega) hcap hstart hlim (by simpa only [hr] using growGlobal h)
  · have h' : localGrowthBlock j ≤ globalGrowthBlock J j := by omega
    have hr : dyadicGrowthRadius J j = localGrowthBlock j * (j+1) := by
      simp [dyadicGrowthRadius, Nat.min_eq_right h']
    rw [hr]
    exact block_growth_exceeds (p := 1) (q := localGrowthBlock j) (B := localGrowthBlock j)
      (K := j+1) (by unfold localGrowthBlock; omega)
      (by rw [Nat.mul_one]; exact Nat.le_refl _) hstart hlim (by simpa only [hr] using growLocal h')

/-- One convenient deletion-capacity condition for both growth estimates:
when the global block wins, its exact required factor is no bigger than
the local block. -/
theorem dyadic_global_delete {J j deleted a : Nat} (hj : 0 < j)
    (hwin : globalGrowthBlock J j ≤ localGrowthBlock j)
    (h : localGrowthBlock j * deleted ≤ a) :
    (768*J)*deleted ≤ j*a := by
  have hblock : 768*J ≤ j*globalGrowthBlock J j :=
    Nat.le_of_lt (Nat.lt_mul_div_succ (768*J) hj)
  calc
    _ ≤ (j*globalGrowthBlock J j)*deleted := Nat.mul_le_mul_right _ hblock
    _ ≤ (j*localGrowthBlock j)*deleted := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwin)
    _ = j*(localGrowthBlock j*deleted) := Nat.mul_assoc _ _ _
    _ ≤ j*a := Nat.mul_le_mul_left _ h

end ErdosPosa
