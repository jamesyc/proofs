module
public import BHPT.CoinTests
public import BHPT.PathCaseTestTransfer
public import BHPT.DegreeLedger
public import BHPT.SmallCoreAnchorMass

@[expose] public section

/-! Literal finite prefix enumerations for the D+/E path laws.
A prescribed internal placement is put in the initial prefix, not
sampled again. Thus an edge with both labels already placed contributes
no extra density factor. -/

namespace BHPT.PathCase.PathEnumeration
open BHPT.SmallCore BHPT.Coins

variable {α β : Type}

/-- Order the roles, with the already installed names in the trail
prefix. All alternatives kept by the literal candidate list are
enumerated once, including every subsequent admissible continuation. -/
def routes (choices : α → List (α × β) → List β) :
    List α → List (α × β) → List (List (α × β))
  | [],P => [P]
  | a::A,P => (choices a P).flatMap fun x => routes choices A ((a,x)::P)

theorem route_tail (choices : α → List (α × β) → List β)
    (A : List α) (P R : List (α × β)) (h : R∈routes choices A P) :
    R.drop A.length=P := by
  induction A generalizing P with
  | nil =>
    have e : R=P := List.mem_singleton.mp h
    simp [e]
  | cons a A ih =>
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    have ind := ih ((a,x)::P) hx
    rw [List.length_cons,List.drop_add_one_eq_tail_drop,ind]
    rfl

theorem route_roles (choices : α → List (α × β) → List β)
    (A : List α) (P R : List (α × β)) (h : R∈routes choices A P) :
    R.map Prod.fst=A.reverse++P.map Prod.fst := by
  induction A generalizing P with
  | nil =>
    have e : R=P := List.mem_singleton.mp h
    simp [e]
  | cons a A ih =>
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    rw [ih ((a,x)::P) hx,List.reverse_cons,List.append_assoc]
    rfl

theorem routes_nodup (choices : α → List (α × β) → List β)
    (nodup : ∀ a P,(choices a P).Nodup) (A : List α) (P : List (α × β)) :
    (routes choices A P).Nodup := by
  induction A generalizing P with
  | nil => simp [routes]
  | cons a A ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => ih _,(nodup a P).imp ?_⟩
    intro x y ne C hC E hE eq
    subst E
    have e := (route_tail choices A _ _ hC).symm.trans (route_tail choices A _ _ hE)
    exact ne (congrArg Prod.snd (List.cons.inj e).1)

/-- Deterministic comparison law, computed from the roles already
fixed, and therefore independent of the values seen during extension. -/
def model (cost : α→List α→Rat) : List α→List α→Rat
  | [],_ => 1
  | a::A,P => cost a P * model cost A (a::P)

theorem model_nonneg (cost : α→List α→Rat)
    (h : ∀ a P,0≤cost a P) (A P : List α) : 0≤model cost A P := by
  induction A generalizing P with
  | nil => change (0:Rat) ≤ 1; decide
  | cons a A ih => exact Rat.mul_nonneg (h a P) (ih _)

/-- The exact length of a flatMap, in the same field as the density
forecasts, without passing through rounded ideal cardinalities. -/
theorem flat_length (L : List β) (F : β→List α) :
    ((L.flatMap F).length:Rat)=(L.map fun a => ((F a).length:Rat)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,Rat.natCast_add,ih,List.map_cons,List.sum_cons]

theorem bounds (choices : α → List (α × β) → List β)
    (lo hi : α→List α→Rat) (good : List α→List (α × β)→Prop)
    (lo0 : ∀ a P,0≤lo a P) (hi0 : ∀ a P,0≤hi a P)
    (extend : ∀ a A P, good (a::A) P → ∀ x∈choices a P,good A ((a,x)::P))
    (price : ∀ a A P,good (a::A) P →
      lo a (P.map Prod.fst)≤((choices a P).length:Rat) ∧
      ((choices a P).length:Rat)≤hi a (P.map Prod.fst))
    (A : List α) (P : List (α × β)) (hp : good A P) :
    model lo A (P.map Prod.fst) ≤ ((routes choices A P).length:Rat) ∧
    ((routes choices A P).length:Rat) ≤ model hi A (P.map Prod.fst) := by
  induction A generalizing P with
  | nil =>
    change (1:Rat)≤1 ∧ (1:Rat)≤1
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons a A ih =>
    let l := model lo A (a::P.map Prod.fst)
    let h := model hi A (a::P.map Prod.fst)
    have r1 : (((choices a P).map fun _ => l).sum) ≤
        (((choices a P).map fun x => ((routes choices A ((a,x)::P)).length:Rat)).sum) := by
      exact rat_sum_map_le _ _ _ (fun x hx => (ih _ (extend a A P hp x hx)).1)
    have r2 : (((choices a P).map fun x => ((routes choices A ((a,x)::P)).length:Rat)).sum) ≤
        (((choices a P).map fun _ => h).sum) := by
      exact rat_sum_map_le _ _ _ (fun x hx => (ih _ (extend a A P hp x hx)).2)
    rw [rat_sum_const,←flat_length] at r1 r2
    change lo a (P.map Prod.fst)*l ≤ ((routes choices (a::A) P).length:Rat) ∧
      ((routes choices (a::A) P).length:Rat) ≤ hi a (P.map Prod.fst)*h
    exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (price a A P hp).1
        (model_nonneg lo lo0 A _)) r1,
      Rat.le_trans r2 (Rat.mul_le_mul_of_nonneg_right (price a A P hp).2
        (model_nonneg hi hi0 A _))⟩

theorem scale_model (cost : α→List α→Rat) (r : Rat) (A P : List α) :
    model (fun a z => r*cost a z) A P=r^A.length * model cost A P := by
  induction A generalizing P with
  | nil => simp [model]
  | cons a A ih =>
    simp only [model,ih,List.length_cons,Rat.pow_succ]
    grind

noncomputable def frozenCenters {u v : Nat} (F : Graph u)
    (P : List (Fin u×Fin v)) (a : Fin u) : List (Fin v) :=
  (P.filter fun x => AdjBit F a x.1).map Prod.snd

noncomputable def common {v : Nat} (G : Graph v) (V : List (Fin v)) (X : List (Fin v)) : List (Fin v) :=
  V.filter fun x => X.all fun y => AdjBit G x y

noncomputable def legalChoices {u v : Nat} (F : Graph u) (G : Graph v)
    (W : Fin u→List (Fin v)) (a : Fin u) (P : List (Fin u×Fin v)) :
    List (Fin v) := Hall.without (common G (W a) (frozenCenters F P a)) (P.map Prod.snd)

theorem legalChoices_nodup {u v : Nat} (F : Graph u) (G : Graph v)
    (W : Fin u→List (Fin v)) (nd : ∀ a,(W a).Nodup) (a : Fin u)
    (P : List (Fin u×Fin v)) : (legalChoices F G W a P).Nodup :=
  Hall.without_nodup ((nd a).filter _)

theorem legalChoices_mem {u v : Nat} (F : Graph u) (G : Graph v)
    (W : Fin u→List (Fin v)) (a : Fin u) (P : List (Fin u×Fin v)) (x : Fin v) :
    x∈legalChoices F G W a P ↔
      x∈W a ∧ x∉P.map Prod.snd ∧
      (∀ b∈P,F.Adj a b.1→G.Adj x b.2) := by
  rw [legalChoices,Hall.mem_without]
  simp only [common,List.mem_filter,List.all_eq_true,frozenCenters,List.mem_map,
    adjBit_true]
  constructor
  · rintro ⟨⟨xw,h⟩,ban⟩
    exact ⟨xw,ban,fun b hb adj => h b.2 ⟨b,⟨hb,adj⟩,rfl⟩⟩
  · rintro ⟨xw,ban,h⟩
    exact ⟨⟨xw,fun y ⟨b,⟨hb,adj⟩,e⟩ => e ▸ h b hb adj⟩,ban⟩

theorem filter_loss {γ : Type} [DecidableEq γ] (L B : List γ) (nd : L.Nodup) :
    L.length ≤ (Hall.without L B).length+B.length := by
  let X := Hall.without L B
  let Y := Hall.without L X
  have sub : X⊆L := fun _ h => (Hall.mem_without.mp h).1
  have leng := Hall.length_without nd (Hall.without_nodup nd) sub
  have z : Y⊆B := by
    intro x h
    have a := Hall.mem_without.mp h
    exact Classical.byContradiction (fun n => a.2 (Hall.mem_without.mpr ⟨a.1,n⟩))
  have b := (Hall.without_nodup nd : Y.Nodup).length_le_of_subset z
  change Y.length≤B.length at b
  change X.length+Y.length=L.length at leng
  change L.length≤X.length+B.length
  omega

theorem legalChoices_bounds {u v : Nat} (F : Graph u) (G : Graph v)
    (W : Fin u→List (Fin v)) (nd : ∀ a,(W a).Nodup) (a : Fin u)
    (P : List (Fin u×Fin v)) :
    (legalChoices F G W a P).length≤(common G (W a) (frozenCenters F P a)).length ∧
    (common G (W a) (frozenCenters F P a)).length ≤
      (legalChoices F G W a P).length+P.length := by
  let U := common G (W a) (frozenCenters F P a)
  exact ⟨List.length_filter_le ..,by
    simpa only [List.length_map,legalChoices,U] using filter_loss U (P.map Prod.snd) ((nd a).filter _)⟩

theorem frozenCenters_short {u v : Nat} (F : Graph u)
    (P : List (Fin u×Fin v)) (a : Fin u)
    (unique : (P.map Prod.fst).Nodup) :
    (frozenCenters F P a).length ≤ F.degree a := by
  let M := (P.filter fun x => AdjBit F a x.1).map Prod.fst
  have d : M.Nodup := by
    simpa only [M,List.filter_map,Function.comp_def,List.Nodup] using unique.filter (AdjBit F a)
  have e : M⊆(List.finRange u).filter (AdjBit F a) := by
    intro b h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hw).2⟩
  have c := adjacent_label_count F a M d
    (fun x hx => (adjBit_true _ _ _).mp (List.mem_filter.mp (e hx)).2)
  simpa only [M,frozenCenters,List.length_map] using c

end BHPT.PathCase.PathEnumeration
