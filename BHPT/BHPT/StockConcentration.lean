module
public import BHPT.InfluenceCauchy
public import BHPT.NibbleRead

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def siteLoad (T : List (SurvivalTerm v)) (x : Fin v) : Rat :=
  (T.map fun t => if x∈t.1 then t.2.abs else 0).sum

theorem siteLoad_nonneg (T : List (SurvivalTerm v)) (x : Fin v) : 0≤siteLoad T x := by
  apply sum_nonneg
  intro t _
  split <;> first | exact Rat.abs_nonneg | exact Rat.le_refl

theorem site_read_bound (T : List (SurvivalTerm v)) (a : Address v m) :
    survivalWidth G T a ≤ ((readSites G a).map (siteLoad T)).sum := by
  let L := readSites G a
  let pay (t : SurvivalTerm v) (x : Fin v) := if x∈t.1 then t.2.abs else 0
  have n0 t x : 0≤pay t x := by
    unfold pay
    split <;> first | exact Rat.abs_nonneg | exact Rat.le_refl
  have each (t : SurvivalTerm v) (_ : t∈T) :
      (if reads G a t then t.2.abs else 0)≤(L.map (pay t)).sum := by
    by_cases h : reads G a t=true
    · obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
      have h' : x∈L := of_decide_eq_true he
      have e := one_mem_le_sum L (pay t) (fun x _ => n0 t x) h'
      rw [ite_eq_left h]
      unfold pay at e
      rwa [ite_eq_left hx] at e
    · rw [ite_eq_right h]
      exact sum_nonneg L _ (fun x _ => n0 t x)
  have h := rat_sum_map_le T _ (fun t => (L.map (pay t)).sum) each
  rw [rat_sum_map_swap] at h
  exact h

theorem sites_nodup (G : Hypergraph v m) (a : Address v m) : (readSites G a).Nodup := by
  cases a with
  | inl e => exact G.vertexNodup e
  | inr x => simp [readSites]

theorem sites_enum (G : Hypergraph v m) (a : Address v m) :
    ((List.finRange v).filter fun x => decide (x∈readSites G a)).Perm (readSites G a) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).filter _) (sites_nodup G a)).mpr
    (fun x => by simp)

theorem rat_sum_perm {L M : List α} (h : L.Perm M) (f : α→Rat) :
    (L.map f).sum=(M.map f).sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap a b L => simp [Rat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem survivalWidth_nonnegative (T : List (SurvivalTerm v)) (a : Address v m) :
    0≤survivalWidth G T a := by
  apply sum_nonneg
  intro t _
  split <;> first | exact Rat.abs_nonneg | exact Rat.le_refl

/-- Pay an edge-mark coin by the probability of its mark and the
absolute weighted pair loads at its read sites. -/
theorem stock_variance (T : List (SurvivalTerm v)) (L : List (Address v m))
    (p : Address v m→Rat) (B : Nat) (R M : Rat) (R0 : 0≤R)
    (p0 : ∀ a∈L, 0≤p a) (stock : ∀ x,siteLoad T x≤M)
    (rank : ∀ a∈L,(readSites G a).length≤B)
    (rate : ∀ x,((L.filter fun a => decide (x∈readSites G a)).map p).sum≤R) :
    (L.map fun a => p a*(survivalWidth G T a)*(survivalWidth G T a)).sum ≤
      (B:Rat)*R*M*((List.finRange v).map (siteLoad T)).sum := by
  let d := survivalWidth G T
  let U := List.finRange v
  let I (a : Address v m) (x : Fin v) := decide (x∈readSites G a)
  let r a := ((U.filter (I a)).map (siteLoad T)).sum
  have wr a : d a≤r a := by
    have eq := rat_sum_perm (sites_enum G a) (siteLoad T)
    calc
      d a ≤ ((readSites G a).map (siteLoad T)).sum := site_read_bound T a
      _ = r a := eq.symm
  have hd : ∀ a∈L, p a*d a*d a≤p a*r a*r a := by
    intro a ha
    have h := RatBounds.square_mono (survivalWidth_nonnegative T a) (wr a)
    exact by
      have e := Rat.mul_le_mul_of_nonneg_left h (p0 a ha)
      simpa only [Rat.mul_assoc] using e
  have cap a (ha : a∈L) : (U.filter (I a)).length≤B := by
    rw [show (U.filter (I a)).length=(readSites G a).length from (sites_enum G a).length_eq]
    exact rank a ha
  have rs := weighted_incidence_variance L U p (siteLoad T) I B R M R0 p0
    (fun x _ => ⟨siteLoad_nonneg T x,stock x⟩) cap (fun x _ => rate x)
  exact Rat.le_trans (rat_sum_map_le L _ _ hd) rs

theorem survival_step_width (T : List (SurvivalTerm v)) (a : Address v m)
    (B : Nat) (M : Rat) (M0 : 0≤M) (stock : ∀ x,siteLoad T x≤M)
    (rank : (readSites G a).length≤B) : survivalWidth G T a≤(B:Rat)*M := by
  have r := site_read_bound (G := G) T a
  have h := rat_sum_map_le (readSites G a) (siteLoad T) (fun _ => M) (fun x _ => stock x)
  rw [rat_sum_const] at h
  exact Rat.le_trans r (Rat.le_trans h
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr rank) M0))

theorem stock_tail (S : State G) (T : List (SurvivalTerm v)) (L : List (Address v m))
    (nd : L.Nodup) (p : Address v m→Rat) (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (B : Nat) (R M : Rat) (R0 : 0≤R) (M0 : 0≤M)
    (stock : ∀ x,siteLoad T x≤M) (rank : ∀ a∈L,(readSites G a).length≤B)
    (rate : ∀ x,((L.filter fun a => decide (x∈readSites G a)).map p).sum≤R)
    (scale δ : Rat) (s0 : 0≤scale) (δ0 : 0≤δ) (r : Nat) (rp : 0<r)
    (step : scale*((B:Rat)*M)≤1/2)
    (var : 2*scale*scale*((B:Rat)*R*M*((List.finRange v).map (siteLoad T)).sum)≤1/2) :
    (1+scale*(δ/(r:Rat)))^r*expectation p L (fun ω =>
      indicator (decide (δ≤survivalScore S T ω-expectation p L (survivalScore S T))))≤2 := by
  apply bernoulli_differences p L nd (survivalScore S T) (survivalWidth G T) law
    (fun a _ => survival_width S T a) scale δ s0 δ0 r rp
  · intro a ha
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (survival_step_width T a B M M0 stock (rank a ha)) s0) step
  · have vs := stock_variance (G := G) T L p B R M R0 (fun a ha => (law a ha).1) stock rank rate
    have pos : 0≤2*scale*scale := Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) s0
    have eq : (L.map fun a => 2*(scale*survivalWidth G T a)*(scale*survivalWidth G T a)*p a).sum =
        2*scale*scale*(L.map fun a => p a*(survivalWidth G T a)*(survivalWidth G T a)).sum := by
      rw [← rat_sum_map_scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      grind
    rw [eq]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left vs pos) var

end BHPT.Nibble
