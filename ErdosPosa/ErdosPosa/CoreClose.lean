module
public import ErdosPosa.MinimumCore
public import ErdosPosa.DenseRetirement

@[expose] public section
namespace ErdosPosa

theorem valid_core_congr {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d : Nat} {B C : List V}
    (hmem : ∀ v, R v → (v ∈ B ↔ v ∈ C)) (h : ValidCore H G R d B) :
    ValidCore H G R d C := by
  intro x hx hxc
  have hxb := fun hB => hxc ((hmem x hx).mp hB)
  obtain ⟨hf, L, hL, hl⟩ := h x hx hxb
  have he : componentAt G (minusList R B) x = componentAt G (minusList R C) x := by
    funext y
    apply propext
    constructor
    · intro p
      exact p.mono (fun {_} hv => ⟨hv.1,fun hc => hv.2 ((hmem _ hv.1).mpr hc)⟩)
    · intro p
      exact p.mono (fun {_} hv => ⟨hv.1,fun hb => hv.2 ((hmem _ hv.1).mp hb)⟩)
  exact ⟨he ▸ hf,L,hL,fun v hv => hl v (he.symm ▸ hv)⟩

private theorem dedup_exists {V : Type} (A : List V) :
    ∃ B : List V, B.Nodup ∧ ∀ v, v ∈ B ↔ v ∈ A := by
  classical
  induction A with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a A ih =>
    obtain ⟨B,hn,hm⟩ := ih
    by_cases h : a ∈ B
    · refine ⟨B,hn,?_⟩
      intro v
      rw [List.mem_cons]
      exact ⟨fun hv => Or.inr ((hm v).mp hv),
        fun hv => hv.elim (fun he => he.symm ▸ h) ((hm v).mpr)⟩
    · exact ⟨a::B,List.nodup_cons.mpr ⟨h,hn⟩,fun v => by simp only [List.mem_cons,hm v]⟩

theorem choose_active_core {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d : Nat} (enum : List V) (hall : ∀ ⦃v⦄, R v → v ∈ enum) :
    ∃ B, B.Nodup ∧ (∀ v ∈ B, R v) ∧ ValidCore H G R d B ∧
      ∀ C, ValidCore H G R d C → B.length ≤ C.length := by
  classical
  obtain ⟨A,ha,hm⟩ := exists_minimum_core (d := d) enum hall
  let F := A.filter (fun v => decide (R v))
  obtain ⟨B,hbn,hmem⟩ := dedup_exists F
  have hB : ∀ v, v ∈ B ↔ R v ∧ v ∈ A := by
    intro v
    simp [hmem v,F,and_comm]
  have hvalid := valid_core_congr
    (B := A) (C := B) (fun v hv => ⟨fun hA => (hB v).mpr ⟨hv,hA⟩,fun hb => ((hB v).mp hb).2⟩) ha
  have hlen : B.length ≤ A.length := hbn.length_le_of_subset (fun {_} h => ((hB _).mp h).2)
  exact ⟨B,hbn,fun x hx => ((hB x).mp hx).1,hvalid,fun _ hc => Nat.le_trans hlen (hm _ hc)⟩

/-- An end-to-end use of the checked minimum-core and sparse exchange
arguments. The two branch certificates are the only nonlogical inputs to
this part: either the dense alternative already yields a retirement, or
the finite incidence estimates can be supplied. -/
theorem retirement_of_core_dichotomy {V A P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {b q t D T cost : Nat}
    (hc : Connected H) (i : P)
    (enum : List V) (hall : ∀ ⦃v⦄, R v → v ∈ enum) (hm : HasModel H G R)
    (hwidth : ∀ I : Region V, (∀ ⦃v⦄, I v → R v) → ¬HasModel H G I → Nonempty (TreeDecomposition G I b))
    (hb : 0 < b) (hq : 0 < q) (ht : 16*b*q ≤ t)
    (hfoot : (16*b*q)*(4*D*T+1) ≤ 2*t) (hcost : (2*q+2)*(2*t) ≤ cost)
    (dichotomy : ∀ B, B.Nodup → (∀ v ∈ B, R v) → ValidCore H G R (2*t) B →
      B ≠ [] → Nonempty (Retirement H G R cost) ∨
        Nonempty (SparseExchangeData (A := A) G R B b q t D T)) :
    Nonempty (Retirement H G R cost) := by
  obtain ⟨B,hBN,hBR,hB,hmin⟩ := choose_active_core (d := 2*t) enum hall
  have hn : B ≠ [] := by
    intro he
    subst B
    exact empty_core_excludes hc i hB hm
  rcases dichotomy B hBN hBR hB hn with hr | ex
  · exact hr
  · obtain ⟨ex⟩ := ex
    exact retire_from_sparse_exchange hc ⟨i⟩ hB hBN hmin hwidth hb hq ht hfoot hcost ex

end ErdosPosa
