module
public import BHPT.AtomDecompIcells
public import BHPT.AtomTraceLaw

@[expose] public section

/-! P2's nominal mass is fixed by the real cropped request list.
The last mark transition into its ordinary slot is constant in the
parent history; adaptive upstream distributions can be arbitrary. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase Coins Nibble

variable {g v : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}

def rowTips (C : Plans B) (i : Fin g) : List (Tip C) :=
    (List.finRange (C i).count).flatMap fun a => [((⟨i,a⟩ : Ticket C),false),(⟨i,a⟩,true)]

theorem rowTips_mem (C : Plans B) (i : Fin g) (t : Tip C) :
    t∈rowTips C i ↔ t.1.1=i := by
  obtain ⟨⟨k,j⟩,b⟩ := t
  constructor
  · intro h
    obtain ⟨a,_,q⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    exact q.elim (fun e=>congrArg (fun t : Tip C=>t.1.1) e)
      (fun e=>congrArg (fun t : Tip C=>t.1.1) e)
  · intro h
    change k=i at h
    subst k
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by cases b <;> simp⟩

theorem rowTips_nodup (C : Plans B) (i : Fin g) : (rowTips C i).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _=>by simp,?_⟩
  apply (List.nodup_finRange (C i).count).imp
  intro a b ne x m y h e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m h
  rcases m with rfl|rfl <;> rcases h with rfl|rfl <;>
    exact ne (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst e)).2)

theorem row_tip_length (C : Plans B) (i : Fin g) :
    ((tipList C).filter (fun t=>decide (t.1.1=i))).length=2*(C i).count := by
  have p : ((tipList C).filter (fun t=>decide (t.1.1=i))).Perm (rowTips C i) := by
    apply (List.perm_ext_iff_of_nodup ((tip_nodup C).filter _) (rowTips_nodup C i)).mpr
    intro t
    simp only [List.mem_filter,tip_mem,true_and,decide_eq_true_eq,rowTips_mem]
  rw [p.length_eq,rowTips,List.length_flatMap]
  change ((List.finRange (C i).count).map (fun _=>2)).sum=2*(C i).count
  rw [DegreeLedger.sum_map_const,List.length_finRange]

def uniformTip (v0 : 0<v) : RevealStep v (v:Rat)⁻¹ where
  mass _ _ := (v:Rat)⁻¹
  nonneg _ _ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  total _ := by
    rw [rat_sum_const,List.length_finRange,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]
  cap _ _ := Rat.le_refl

theorem uniform_tip_marginal (v0 : 0<v) (F : List (WeightedTrace v)) (y : Fin v) :
    traceMarginal (reveal (freeStep (uniformTip v0)) F) 0 y=
      (v:Rat)⁻¹*totalTraceMass F := by
  rw [trace_new_marginal,totalTraceMass,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact Rat.mul_comm .. 

namespace Program
variable {K n w l : Nat} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed v)

theorem marked_cells_uniform_marginal (v0 : 0<v)
    (pre : (S.trim C high ok).body.Cell→List (WeightedTrace v))
    (norm : ∀ z,totalTraceMass (pre z)=1) (i : Fin g) (y : Fin v) :
    (((S.cells C high ok).filter (S.flagged C high ok)).map (fun z=>
      if ((S.trim C high ok).templates I z.1).guest=i then
        traceMarginal (reveal (freeStep (uniformTip v0)) (pre z)) 0 y else 0)).sum
      = (2*(C i).count:Nat)/(v:Rat) := by
  rw [S.cell_sum]
  simp only [S.tip_guest,uniform_tip_marginal,norm,Rat.mul_one]
  have e : (fun t : Tip C=>if t.1.1=i then (v:Rat)⁻¹ else 0) =
      (fun t : Tip C=>if decide (t.1.1=i) then (v:Rat)⁻¹ else 0) := by
    funext t
    simp
  rw [e,←sum_filter_as_ite,rat_sum_const,row_tip_length]
  rfl

end Program
end BHPT.AtomPrep.Parity
