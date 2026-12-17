module
public import BHPT.PathCaseOddHost
public import BHPT.PathCaseParityAB

@[expose] public section

/-! A balanced incidence graph admits Hall by a small-row test, a
large-set moment test, and a small reverse-row test. For the odd
host, the right objects are actual incident physical edges. -/

namespace BHPT.PathCase.ParityHall
open SmallCore

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable (r : α → β → Prop) [DecidableRel r]

omit [DecidableEq α] in
theorem balanced_expansion_cut {A : List α} {B : List β}
    (ad : A.Nodup) (bd : B.Nodup) (eq : A.length=B.length)
    (q s : Nat) (forward : ∀ a∈A,q≤(Hall.neighbors r [a] B).length)
    (reverse : ∀ b∈B,s≤(Hall.neighbors (fun b a => r a b) [b] A).length)
    (wide : ∀ W : List α, W.Nodup → W⊆A → q<W.length →
        A.length<s+(Hall.neighbors r W B).length) :
    Hall.CutCondition r A B := by
  intro W wd sub
  by_cases h0 : W=[]
  · simp [h0]
  by_cases h : W.length≤q
  · obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp
      (by rw [List.length_pos_iff]; exact h0)
    have bound := forward a (sub ha)
    have sub2 : Hall.neighbors r [a] B⊆Hall.neighbors r W B := by
      intro b hb
      obtain ⟨x,hb',x',xR⟩ := (Hall.mem_neighbors r).mp hb
      have e : hb'=a := List.mem_singleton.mp x'
      exact (Hall.mem_neighbors r).mpr ⟨x,a,ha,e ▸ xR⟩
    exact Nat.le_trans h (Nat.le_trans bound ((Hall.neighbors_nodup r [a] bd).length_le_of_subset sub2))
  let V := Hall.neighbors r W B
  have w := wide W wd sub (by omega)
  change A.length<s+V.length at w
  apply Classical.byContradiction
  intro hn
  change ¬W.length≤V.length at hn
  have Bsub : V⊆B := fun b hb => ((Hall.mem_neighbors r).mp hb).1
  have Bnd := Hall.neighbors_nodup r W bd
  have rem := Hall.length_without bd Bnd Bsub
  change V.length+(Hall.without B V).length=B.length at rem
  have outside : 0<(Hall.without B V).length := by
    have LL := wd.length_le_of_subset sub
    omega
  obtain ⟨b,hb⟩ := List.length_pos_iff_exists_mem.mp outside
  have bm := Hall.mem_without.mp hb
  let R := Hall.neighbors (fun b a => r a b) [b] A
  have nd : (W++R).Nodup := by
    refine List.nodup_append.mpr ⟨wd,Hall.neighbors_nodup _ _ ad,?_⟩
    intro a ha c hc e
    subst c
    obtain ⟨_,y,hy,rel⟩ := (Hall.mem_neighbors (fun b a => r a b)).mp hc
    obtain rfl := List.mem_singleton.mp hy
    exact bm.2 ((Hall.mem_neighbors r).mpr ⟨bm.1,a,ha,rel⟩)
  have union : W++R⊆A := by
    intro x hx
    rcases List.mem_append.mp hx with e|e
    · exact sub e
    · exact ((Hall.mem_neighbors _).mp e).1
  have sum := nd.length_le_of_subset union
  rw [List.length_append] at sum
  have low := reverse b bm.1
  change s≤R.length at low
  omega

end BHPT.PathCase.ParityHall

namespace BHPT.PathCase.OddRow
open SmallCore
variable {v g : Nat}

theorem pay_from_two_sided_counts (J : OddRow g) (H : Graph v) (o : Fin v)
    (W : Fin g → Fin v → Bool) (q s : Nat)
    (quota : J.anchored.length+2*J.passing.length=H.degree o)
    (forward : ∀ a∈J.roles,q≤(Hall.neighbors (J.legal o W) [a] (oddEdges H o)).length)
    (reverse : ∀ e∈oddEdges H o,s≤(Hall.neighbors (fun e a => J.legal o W a e) [e] J.roles).length)
    (L U : List J.Role → Rat)
    (Ln : ∀ X,0≤L X) (Un : ∀ X,0≤U X)
    (first : ∀ X : List J.Role, X.Nodup → X⊆J.roles → q<X.length →
      L X≤(X.map (ParityHall.single (fun e a => J.legal o W a e) (oddEdges H o))).sum)
    (second : ∀ X : List J.Role, X.Nodup → X⊆J.roles → q<X.length →
      (X.map fun a => (X.map (ParityHall.pair (fun e a => J.legal o W a e) (oddEdges H o) a)).sum).sum≤U X)
    (strict : ∀ X : List J.Role, X.Nodup → X⊆J.roles → q<X.length →
      ((J.roles.length-s:Nat):Rat)*U X<L X*L X)
    (s0 : s≤J.roles.length) :
    Nonempty (J.OddReceipt H o W) := by
  apply J.oddReceipt H o W quota
  have same : J.roles.length=(oddEdges H o).length := by
    rw [J.roles_length,quota]
    rfl
  apply ParityHall.balanced_expansion_cut _ J.roles_nd (oddEdges_nd H o) same q s forward reverse
  intro X xd sub large
  have q := ParityHall.support_from_row_counts (fun e a => J.legal o W a e) (oddEdges H o) X
    (oddEdges_nd H o) (L X) (U X) (Ln X) (Un X)
    (first X xd sub large) (second X xd sub large) (J.roles.length-s) (strict X xd sub large)
  change J.roles.length-s < (Hall.neighbors (J.legal o W) X (oddEdges H o)).length at q
  omega

end BHPT.PathCase.OddRow
