module
public import BHPT.NibblePadRank

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat}

theorem tracked_initial_support (G : Hypergraph v m) (x : Fin v) :
    tracked (initial G) x=(List.finRange m).filter (fun e => decide (x∈G.support e)) := by
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  change touching (initial G) [x] e=true ↔ decide (x∈G.support e)=true
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    have e : y=x := List.mem_singleton.mp (of_decide_eq_true eq)
    exact e ▸ hy
  · intro h
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun _ _ => rfl),List.any_eq_true.mpr
      ⟨x,h,decide_eq_true (List.mem_singleton_self x)⟩⟩

theorem initial_pad_old_stock (G : Hypergraph v m) (B : Nat) (x : Fin v) (a : Fin m→Rat) :
    rowStock (initial (padRank G B)) (oldSite m B x) a=rowStock (initial G) x a := by
  unfold rowStock
  rw [tracked_initial_support,tracked_initial_support]
  simp only [support_pad_original_iff]

theorem sum_unique_cap {α : Type} (L : List α) (nd : L.Nodup)
    (unique : ∀ x∈L,∀ y∈L,x=y) (f : α→Rat) (M : Rat) (M0 : 0≤M)
    (bounds : ∀ x∈L,f x≤M) : (L.map f).sum≤M := by
  cases L with
  | nil => exact M0
  | cons x X =>
    have e : X=[] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy => by
      have q := unique x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)
      exact (List.nodup_cons.mp nd).1 (q.symm ▸ hy))
    subst X
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] using bounds x (by simp)

theorem padded_row_bound (G : Hypergraph v m) (B : Nat) (a : Fin m→Rat)
    (old : ∀ x,rowStock (initial G) x a≤1) (weights : ∀ e,a e≤1) (x : Fin (v+m*B)) :
    rowStock (initial (padRank G B)) x a≤1 := by
  by_cases h : x.val<v
  · let y : Fin v := ⟨x.val,h⟩
    have e : oldSite m B y=x := Fin.ext rfl
    rw [←e,initial_pad_old_stock]
    exact old y
  · have fresh : v≤x.val := by omega
    rw [rowStock,tracked_initial_support]
    apply sum_unique_cap _ ((List.nodup_finRange _).filter _) _ _ _ (by decide) (fun e _ => weights e)
    intro e he f hf
    exact support_private_owner G B fresh (of_decide_eq_true (List.mem_filter.mp he).2)
      (of_decide_eq_true (List.mem_filter.mp hf).2)

theorem initial_incidence {v m : Nat} (G : Hypergraph v m) (x : Fin v) (e : Fin m) :
    addressIncidence (initial G) x e=true ↔ x∈G.support e := by
  simp [addressIncidence,initial,List.all_eq_true]

theorem padded_pair_bound (G : Hypergraph v m) (B : Nat) (a : Fin m→Rat) (p : Rat)
    (p0 : 0≤p) (weights : ∀ e,a e≤p)
    (old : ∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤p)
    (x y : Fin (v+m*B)) :
    pairMass (List.finRange m) (addressIncidence (initial (padRank G B))) a x y≤p := by
  let pfx := addressIncidence (initial (padRank G B))
  let mask (x y : Fin (v+m*B)) (e : Fin m) :=
    decide (x≠y ∧ pfx x e=true ∧ pfx y e=true)
  have eq x y : pairMass (List.finRange m) pfx a x y=((List.finRange m).filter (mask x y) |>.map a).sum := by
    unfold pairMass
    rw [sum_filter_as_ite]
    simp only [mask,decide_eq_true_eq]
  have priv b (fresh : v≤b.val) (c : Fin (v+m*B)) :
      ((List.finRange m).filter (mask b c) |>.map a).sum≤p := by
    apply sum_unique_cap _ ((List.nodup_finRange _).filter _) _ _ _ p0 (fun e _ => weights e)
    intro e he f hf
    have e' : b≠c ∧ pfx b e=true ∧ pfx c e=true := of_decide_eq_true (List.mem_filter.mp he).2
    have f' : b≠c ∧ pfx b f=true ∧ pfx c f=true := of_decide_eq_true (List.mem_filter.mp hf).2
    exact support_private_owner G B fresh ((initial_incidence _ b e).mp e'.2.1)
      ((initial_incidence _ b f).mp f'.2.1)
  by_cases hx : x.val<v <;> by_cases hy : y.val<v
  · let u : Fin v := ⟨x.val,hx⟩
    let w : Fin v := ⟨y.val,hy⟩
    have eu : oldSite m B u=x := Fin.ext rfl
    have ew : oldSite m B w=y := Fin.ext rfl
    rw [←eu,←ew]
    have oldEq : ∀ e b,pfx (oldSite m B b) e=addressIncidence (initial G) b e := by
      intro e b
      apply Bool.eq_iff_iff.mpr
      rw [initial_incidence,initial_incidence]
      exact old_site_exact G B b e
    unfold pairMass
    have E : (oldSite m B u≠oldSite m B w) ↔ u≠w := by
      constructor
      · intro h e
        exact h (congrArg (oldSite m B) e)
      · intro h e
        exact h (oldSite_inj e)
    change ((List.finRange m).map (fun e => if oldSite m B u≠oldSite m B w ∧
      pfx (oldSite m B u) e=true ∧ pfx (oldSite m B w) e=true then a e else 0)).sum≤p
    unfold pairMass at old
    simpa only [oldEq,E] using old u w
  · rw [eq]
    have e : mask x y=mask y x := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [mask,decide_eq_true_eq]
      constructor <;> rintro ⟨h,a,b⟩ <;> exact ⟨h.symm,b,a⟩
    rw [e]
    exact priv y (by omega) x
  · rw [eq]
    exact priv x (by omega) y
  · rw [eq]
    exact priv x (by omega) y

theorem lift_factor_initial (G : Hypergraph v m) (B : Nat) (a : Fin m→Rat) (f : Factor v m) :
    originalObservation (padRank G B) a (liftFactor B f)=originalObservation G a f := by
  unfold originalObservation liftFactor
  rw [initial_pad_old_stock]

theorem lift_factor_shape (B : Nat) (T : List (Factor v m)) (nd : (T.map Factor.site).Nodup) :
    ((T.map (liftFactor B)).map Factor.site).Nodup := by
  rw [List.map_map]
  change (T.map (oldSite m B ∘ Factor.site)).Nodup
  rw [←List.map_map]
  exact nodup_key_of_injective_on _ _ nd (fun _ _ h => oldSite_inj h)

theorem lift_term_site_iff (B : Nat) (T : List (Factor v m)) (x : Fin v) :
    hasSite (T.map (liftFactor B)) (oldSite m B x)=true ↔ hasSite T x=true := by
  simp only [hasSite,List.any_map,List.any_eq_true,Function.comp_def,decide_eq_true_eq]
  constructor
  · rintro ⟨f,h,e⟩
    exact ⟨f,h,oldSite_inj e⟩
  · rintro ⟨f,h,e⟩
    exact ⟨f,h,congrArg (oldSite m B) e⟩

theorem lift_test_site_count (B : Nat) (T : ProductTest v m) (x : Fin (v+m*B)) (D : Nat)
    (degree : ∀ y,count T (fun t => hasSite t y)≤D) :
    count (liftTest B T) (fun t => hasSite t x)≤D := by
  unfold count liftTest
  rw [List.filter_map,List.length_map]
  by_cases h : x.val<v
  · let y : Fin v := ⟨x.val,h⟩
    have e : oldSite m B y=x := Fin.ext rfl
    rw [←e]
    have eq : ((fun t => hasSite t (oldSite m B y)) ∘ fun t => t.map (liftFactor B))=fun t => hasSite t y := by
      funext t
      exact Bool.eq_iff_iff.mpr (lift_term_site_iff B t y)
    rw [eq]
    exact degree y
  · have no : ((fun t => hasSite t x) ∘ fun t : List (Factor v m) => t.map (liftFactor B))=fun _ => false := by
      funext t
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_def,hasSite,List.any_map,List.any_eq_true,decide_eq_true_eq,Bool.false_eq_true,iff_false]
      rintro ⟨f,hf,eq⟩
      have val := congrArg Fin.val eq
      change f.site.val=x.val at val
      have b := f.site.isLt
      omega
    rw [no]
    have e : (T.filter (fun _ => false))=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun t ht => by have h := (List.mem_filter.mp ht).2; cases h)
    rw [e]
    exact Nat.zero_le _

theorem lift_fractional_tests {ι : Type} (G : Hypergraph v m) (B D : Nat) (C : Rat)
    (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (given : FractionalTests G a B D C ι L T U) :
    FractionalTests (padRank G B) a B D C ι L (fun j => liftTest B (T j)) (fun j => (U j).map (oldSite m B)) := by
  constructor
  · intro j hj t ht f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact given.boxed j hj u hu b hb
  · intro j hj t ht f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    rw [lift_factor_initial]
    exact given.initial j hj u hu b hb
  · intro j hj t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    rw [List.length_map]
    exact ⟨(given.shape j hj u hu).1,lift_factor_shape B u (given.shape j hj u hu).2⟩
  · intro j hj x
    exact lift_test_site_count B (T j) x D (given.degree j hj)
  · intro j hj t ht f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact List.mem_map.mpr ⟨b.site,given.covers j hj u hu b hb,rfl⟩
  · intro j hj
    exact nodup_key_of_injective_on _ _ (given.nd j hj) (fun _ _ h => oldSite_inj h)

end BHPT.Nibble

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat}

theorem pad_rows_count {ι : Type} (G : Hypergraph v m) (B : Nat) (a : Fin m→Rat)
    (L : List ι) (T : ι→ProductTest v m) :
    (fractionRows (padRank G B) a L (fun j => liftTest B (T j))).length=
      (fractionRows G a L T).length+m*B := by
  simp only [fractionRows,List.length_append,List.length_map,List.length_finRange]
  suffices h : (L.flatMap (fun j => (liftTest B (T j)).flatMap
      (fun t => t.map (fun f => (f.site,factorWeight a f))))).length=
      (L.flatMap (fun j => (T j).flatMap
      (fun t => t.map (fun f => (f.site,factorWeight a f))))).length by omega
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih]
    congr 1
    unfold liftTest
    rw [List.flatMap_map]
    induction T j with
    | nil => rfl
    | cons t S ih' =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,ih']

/-- Variable-rank version of the same uniform matching theorem.
Padding is private per hyperedge. The extra per-edge cap is essential
for rank-one supports, where true pair loads alone control no weight.
Padding costs only the displayed number of deterministic row tests. -/
theorem uniform_bounded_rank_matching (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    ∃ N₀ : Nat,∀ N≥N₀,∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length≤B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e ∧ a e≤1 ∧ a e≤Pair/(N.log2:Rat)^3) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+m*B+2*L.length≤N^K →
      ∃ S : State G,S.matching.Nodup ∧ ∀ t∈L,Box (actualTest S (T t)-referenceTest (T t)) (η*(N:Rat)) := by
  obtain ⟨N₀,H⟩ := uniform_fractional_matching B D K B1 C Ucap Tcap Pair η C1 U0 T0 Pair0 η0
  refine ⟨N₀,?_⟩
  intro N Nbig ι v m G a L T U cap given weights rows pairs sizes many
  let G' := padRank G B
  let T' j := liftTest B (T j)
  let U' j := (U j).map (oldSite m B)
  have l0 : 0≤(N.log2:Rat)^3 := Rat.pow_nonneg Rat.natCast_nonneg
  have ip : 0≤((N.log2:Rat)^3)⁻¹ := by
    by_cases h : (N.log2:Rat)^3=0
    · rw [h,Rat.inv_zero]; exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne l0 (fun e => h e.symm)))
  have p0 : 0≤Pair/(N.log2:Rat)^3 := Rat.mul_nonneg Pair0 ip
  obtain ⟨S,nd,done⟩ := H N Nbig G' a L T' U' (pad_rank_exact G B cap)
    (lift_fractional_tests G B D C a L T U given) (fun e => (weights e).1)
    (padded_row_bound G B a rows (fun e => (weights e).2.1))
    (padded_pair_bound G B a _ p0 (fun e => (weights e).2.2) pairs)
    (fun j hj => by simpa only [T',U',liftTest,List.length_map] using sizes j hj)
    (by simpa only [G',T',pad_rows_count] using many)
  refine ⟨projectPad G B S,nd,?_⟩
  intro t ht
  have h := done t ht
  change Box (actualTest S (liftTest B (T t))-referenceTest (liftTest B (T t))) _ at h
  rwa [lift_test_actual,lift_test_reference] at h

end BHPT.Nibble
