module
public import BHPT.PathChestRelativeCover

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! One deletion lists at most two labels. Charge only deleted
edges incident with an actual prescribed vertex. In particular no
term of order the *total* size of the annulus occurs. -/

def damaged (R : ArcStock b) (B : List (Site b)) :=
  B.flatMap fun x => labels (incident R x)

theorem damaged_price {B : List (Site b)} (sub : B ⊆ sites M)
    (bound : ∀ u ∈ sites M, mass (incident R u) ≤ e) :
    mass (damaged R B) ≤ (B.length:Rat)*(2*e) := by
  induction B with
  | nil => simp [damaged,mass]
  | cons u B ih =>
    obtain ⟨h,s⟩ := List.cons_subset.mp sub
    have mul : mass (labels (incident R u)) = 2*mass (incident R u) := by
      simp [mass,label_count,Rat.natCast_mul,Rat.mul_comm]
    have B1 := ih s
    have B2 := bound u h
    rw [show damaged R (u::B) = labels (incident R u) ++ damaged R B from rfl,
      rat_append,mul,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    grind

def Held (E X : ArcStock b) (I : List (Fin b)) :=
  ∀ e ∈ rim I E, e ∈ X

def Account (E X R : ArcStock b) (I : List (Fin b)) :=
  ∀ e ∈ rim I E, e ∈ R ∨ e ∈ X

theorem clean_reads (pay : Account E X R M) {c : Role} {B : List (Site b)}
    (sub : B ⊆ sites M) {z} (hz : z ∈ M) (ok : z ∉ damaged R B)
    (h : canSee E c B z = true) : canSee X c B z = true := by
  apply List.all_eq_true.mpr
  intro u hu
  have f : linked E (c,z) u = true := List.all_eq_true.mp h u hu
  have g := at_site.mp (sub hu)
  rw [linked,decide_eq_true_eq] at f ⊢
  rcases f with a|a
  · refine Or.inl ((pay _ (rim_iff.mpr ⟨a,hz,g⟩)).resolve_left ?_)
    intro r
    have t := (incident_mem (x:=u)).mpr ⟨r,.inr rfl⟩
    exact ok (List.mem_flatMap.mpr ⟨u,hu,(has_labels t).1⟩)
  · refine Or.inr ((pay _ (rim_iff.mpr ⟨a,g,hz⟩)).resolve_left ?_)
    intro r
    have t := (incident_mem (x:=u)).mpr ⟨r,.inl rfl⟩
    exact ok (List.mem_flatMap.mpr ⟨u,hu,(has_labels t).2⟩)

theorem affected (pay : Account E X R M) {c : Role} {B : List (Site b)}
    (sub : B ⊆ sites M) (s : L ⊆ M) (nd : L.Nodup) :
    hits E c B L ≤ hits X c B L + (damaged R B).length := by
  unfold hits
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,←List.length_append]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro z hz
  have h := List.mem_filter.mp hz
  by_cases k : z ∈ damaged R B
  · exact List.mem_append_right _ k
  exact List.mem_append_left _ (List.mem_filter.mpr
    ⟨h.1,clean_reads pay sub (s h.1) k h.2⟩)

theorem transfer (pay : Account E X R M) (sub : X ⊆ E)
    (bound : ∀ u ∈ sites M, mass (incident R u) ≤ e) (e0 : 0 ≤ e)
    (s : L ⊆ M) (nd : L.Nodup) (reg : Regular E M L p d)
    (room : 16*e + d*mass L ≤ q*mass L) :
    Regular X M L p q := by
  intro c B h m
  have fee := Rat.le_trans (damaged_price m bound)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h.1)
      (Rat.mul_nonneg (show 0 ≤ (2:Rat) by decide) e0))
  rw [Rat.natCast_ofNat] at fee
  have op := Rat.natCast_le_natCast.mpr (affected (c:=c) pay m s nd)
  rw [Rat.natCast_add] at op
  have up := Rat.natCast_le_natCast.mpr (count_sub (c:=c) (B:=B) sub L)
  have same : Near (hits X c B L) (hits E c B L) (16*e) := by
    unfold mass at fee
    exact ⟨by grind,by grind⟩
  exact (same.combine (reg c B h m)).grow room

end BHPT.PathCase.Engine.Cascade
