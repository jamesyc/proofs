module
public import BHPT.PathCaseMultiplicity
public import BHPT.NibbleSurvival
public import BHPT.AtomReadProducts
public import BHPT.AtomColorComposed

@[expose] public section

/-! The probabilistic inequality in a single nibble round is for
actual accepted atom assignments. Only their dominating raw proposal
families factor. The state (and all earlier choices) may be fixed
arbitrarily; no independence is claimed for accepted placements. -/
namespace BHPT.PathCase
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge
variable {v m : Nat} {G : Hypergraph v m}

def proposalRead {α : Type} [DecidableEq α] (A : List α) : ReadTerm α where
  addresses := A
  eval ω := indicator (A.any ω)
  reads ω φ h := by
    apply congrArg indicator
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨a,ha,q⟩
      exact ⟨a,ha,(h a ha).symm.trans q⟩
    · rintro ⟨a,ha,q⟩
      exact ⟨a,ha,(h a ha).trans q⟩

theorem proposal_union {α : Type} [DecidableEq α] (p : α→Rat) (L A : List α)
    (nd : L.Nodup) (sub : A ⊆ L) (law : ∀ a∈L,0≤p a∧p a≤1) :
    expectation p L (proposalRead A).eval≤(A.map p).sum := by
  have b := union_bound p L law A (fun a ω=>ω a)
  rw [List.map_congr_left (fun a ha=>coin_address_mean L p nd a (sub ha))] at b
  exact b

private theorem all_proposed_product {α : Type} [DecidableEq α] (W : List (List α)) (ω : α→Bool) :
    indicator (W.all fun A=>A.any ω)=productValue (W.map proposalRead) ω := by
  induction W with
  | nil => rfl
  | cons A W ih =>
    change indicator (A.any ω && W.all (fun A=>A.any ω)) =
      indicator (A.any ω)*productValue (W.map proposalRead) ω
    rw [←ih]
    cases A.any ω <;> cases W.all (fun A=>A.any ω) <;> simp [indicator]

theorem round_joint_acceptance (S : State G) (p : Address v m→Rat)
    (law : ∀ a,0≤p a∧p a≤1) (W : List (List (Fin m)))
    (disj : W.Pairwise (fun A B=>∀ a∈B,a∉A))
    (q : Rat) (q0 : 0≤q) (cap : ∀ A∈W,(A.map (fun e=>p (.inl e))).sum≤q) :
    expectation p (addresses v m) (fun ω=>indicator
      (W.all fun A=>A.any (fun e=>decide (e∈selected S (fun e=>ω (.inl e)))))) ≤ q^W.length := by
  let U := addresses v m
  let I := W.map (fun A=>A.map (Sum.inl : Fin m→Address v m))
  have boundJoint := exp_mono p U (fun a _=>law a)
    (fun ω=>indicator (W.all fun A=>A.any (fun e=>decide (e∈selected S (fun e=>ω (.inl e))))))
    (fun ω=>indicator (I.all fun A=>A.any ω)) (by
      intro ω
      cases h : W.all (fun A=>A.any (fun e=>decide (e∈selected S (fun e=>ω (.inl e)))))
      · change (0:Rat)≤indicator (I.all fun A=>A.any ω)
        cases I.all (fun A=>A.any ω) <;> decide
      · have eq : (I.all fun A=>A.any ω)=true := by
          apply List.all_eq_true.mpr
          intro A ma
          obtain ⟨C,hc,rfl⟩ := List.mem_map.mp ma
          obtain ⟨j,hj,hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp h C hc)
          exact List.any_eq_true.mpr ⟨.inl j,List.mem_map.mpr ⟨j,hj,rfl⟩,
            (Bool.and_eq_true_iff.mp (selected_proposed (of_decide_eq_true hp))).1⟩
        simp [eq,indicator])
  apply Rat.le_trans boundJoint
  have apart : I.Pairwise (fun A B=>∀ a∈B,a∉A) := by
    apply List.pairwise_map.mpr
    apply disj.imp
    rintro A B h t ht hm
    obtain ⟨a,ha,e⟩ := List.mem_map.mp ht
    obtain ⟨b,hb,f⟩ := List.mem_map.mp hm
    exact h a ha ((Sum.inl.inj (e.trans f.symm)).symm ▸ hb)
  have sub (a : Address v m) : a∈U := address_mem a
  rw [funext (all_proposed_product I),disjoint_product_many _ _ (addresses_nodup v m) _
    (fun a _=>sub a) (List.pairwise_map.mpr apart),List.map_map]
  change ((I.map fun A=>expectation p U (proposalRead A).eval).prod)≤q^W.length
  have weight (A : List (Address v m)) :
      0≤expectation p U (proposalRead A).eval := by
    have z := exp_mono p U (fun a _=>law a) (fun _=>0) (proposalRead A).eval (by
      intro ω
      change 0≤indicator (A.any ω)
      cases A.any ω <;> decide)
    simpa only [exp_const] using z
  have up (A : List (Fin m)) (h : A∈W) :
      expectation p U (proposalRead (A.map Sum.inl)).eval≤q := by
    have e := proposal_union p U (A.map Sum.inl) (addresses_nodup v m) (fun a _=>sub a) (fun a _=>law a)
    rw [List.map_map] at e
    exact Rat.le_trans e (cap A h)
  clear boundJoint apart disj S cap
  unfold I
  induction W with
  | nil => simp
  | cons A W ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ]
    have e := up A (by simp)
    have f := ih (fun a h=>up a (by simp [h]))
    rw [Rat.mul_comm (q^W.length) q]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left f (weight _)) (Rat.mul_le_mul_of_nonneg_right e (Rat.pow_nonneg q0))

end BHPT.PathCase
