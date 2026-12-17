module
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! Exact symmetric difference for the A raw reserve. A protected
stock lower inclusion and an upper residual degree suffice to
bound both directional edits at each actual host. -/

namespace BHPT.PathCase
open BHPT.SmallCore

variable {v : Nat}

def Common (A B : Graph v) : List (Edge v) :=
  A.edges.filter (fun e => decide (e∈B.edges))

def Remove (A B : Graph v) : List (Edge v) := Hall.without A.edges B.edges

theorem common_perm (A B : Graph v) : (Common A B).Perm (Common B A) := by
  apply (List.perm_ext_iff_of_nodup (A.nodup.filter _) (B.nodup.filter _)).mpr
  intro e
  simp only [List.mem_filter,decide_eq_true_eq,and_comm]

theorem remove_partition (A B : Graph v) : (Common A B ++ Remove A B).Perm A.edges := by
  have cd : (Common A B).Nodup := A.nodup.filter _
  have sub : Common A B ⊆ A.edges := fun e h => (List.mem_filter.mp h).1
  have e := Hall.perm_without A.nodup cd sub
  have q : (Hall.without A.edges (Common A B)).Perm (Remove A B) := by
    apply (List.perm_ext_iff_of_nodup (Hall.without_nodup A.nodup) (Hall.without_nodup A.nodup)).mpr
    intro f
    unfold Common
    rw [Hall.mem_without,Hall.mem_without]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun e => hb (List.mem_filter.mpr ⟨ha,decide_eq_true e⟩)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun h => hb (of_decide_eq_true (List.mem_filter.mp h).2)⟩
  exact (q.append_left _).symm.trans e

theorem remainder_degree_close (Q H : Graph v) (x : Fin v) (s b : Nat)
    (shield : edgeIncidence x (Remove Q H) ≤ s)
    (upper : H.degree x ≤ Q.degree x+b) :
    edgeIncidence x (Remove H Q) + edgeIncidence x (Remove Q H) ≤ b+2*s := by
  have a := edgeIncidence_perm x (remove_partition Q H)
  have k := edgeIncidence_perm x (remove_partition H Q)
  have e := edgeIncidence_perm x (common_perm Q H)
  rw [edgeIncidence_append] at a k
  change _ = Q.degree x at a
  change _ = H.degree x at k
  omega

private theorem edits_triangle {α : Type} (W : List α) (f g h : α → Bool) :
    edits W f h ≤ edits W f g+edits W g h := by
  induction W with
  | nil => simp [edits]
  | cons a W ih =>
    cases A : f a <;> cases B : g a <;> cases C : h a <;>
      simp [edits,A,B,C] at ih ⊢ <;> omega

private theorem remove_adj_common (A B : Graph v) (x y : Fin v) :
    (GraphRemainder A (Remove A B)).Adj x y ↔ (GraphRemainder B (Remove B A)).Adj x y := by
  have law (a b : Graph v) (e : Edge v) :
      e∈(GraphRemainder a (Remove a b)).edges ↔ e∈a.edges ∧ e∈b.edges := by
    change e∈Hall.without a.edges (Hall.without a.edges b.edges) ↔ _
    simp only [Hall.mem_without]
    exact ⟨fun h => ⟨h.1,Classical.byContradiction (fun b => h.2 ⟨h.1,b⟩)⟩,
      fun h => ⟨h.1,fun b => b.2 h.2⟩⟩
  constructor <;> rintro ⟨e,em,r⟩ <;> refine ⟨e,?_,r⟩
  · exact (law B A e).mpr ((law A B e).mp em).symm
  · exact (law A B e).mpr ((law B A e).mp em).symm

private theorem remove_bit (A B : Graph v) (x : Fin v) :
    AdjBit (GraphRemainder A (Remove A B)) x = AdjBit (GraphRemainder B (Remove B A)) x := by
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [adjBit_true,adjBit_true]
  exact remove_adj_common A B x y

theorem adjacent_edit_bound (A B : Graph v) (x : Fin v)
    (W : List (Fin v)) (nd : W.Nodup) :
    edits W (AdjBit A x) (AdjBit B x) ≤
      edgeIncidence x (Remove A B)+edgeIncidence x (Remove B A) := by
  have h := edits_triangle W (AdjBit A x) (AdjBit (GraphRemainder A (Remove A B)) x) (AdjBit B x)
  have a := degree_edits A (Remove A B) x W nd
  have b := degree_edits B (Remove B A) x W nd
  rw [←remove_bit A B x,edits_comm] at b
  omega

end BHPT.PathCase
