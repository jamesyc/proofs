module
public import BHPT.PathCaseP2MarkedCensus
public import BHPT.AtomTraceLaw

@[expose] public section

/-! The candidate family for one prescribed cropped endpoint image
is a list of genuine assignment coordinates in the live matching.
Its weight is the actual one-cell fractional score, not a newly
estimated independent probability. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g j c : Nat} {F : Fin j→AtomTemplate v g} {P : BulkPaint v g c}

namespace BulkProgram
variable (A : BulkProgram F P) (st : BulkStatus v g) (σ : BulkTape v g c)

def endpointHit (a : Fin j) (x : Fin (F a).free) (y : Fin v) (z : AtomChoice F) : Bool :=
  if h : z.1=a then decide ((h ▸ z.2 : AtomRealization (F a)).atFree x=y) else false

noncomputable def endpointCandidates (a : Fin j) (x : Fin (F a).free) (y : Fin v) :=
  (List.finRange (A.live st σ).length).filter fun i=>endpointHit a x y ((A.live st σ).get i)

theorem endpoint_candidates_owner (a : Fin j) (x : Fin (F a).free) (y : Fin v)
    (i : Fin (A.live st σ).length) (h : i∈A.endpointCandidates st σ a x y) :
    ((A.live st σ).get i).1=a := by
  have z := (List.mem_filter.mp h).2
  by_cases same : ((A.live st σ).get i).1=a
  · exact same
  · simp only [endpointHit,dite_eq_right same] at z
    cases z

theorem endpoint_candidates_disjoint {a b : Fin j} (ab : a≠b)
    (x : Fin (F a).free) (y : Fin (F b).free) (u v₁ : Fin v) :
    ∀ i∈A.endpointCandidates st σ b y v₁,i∉A.endpointCandidates st σ a x u := by
  intro i hb ha
  exact ab ((A.endpoint_candidates_owner st σ a x u i ha).symm.trans
    (A.endpoint_candidates_owner st σ b y v₁ i hb))

theorem endpoint_candidates_mass (a : Fin j) (x : Fin (F a).free) (y : Fin v) :
    ((A.endpointCandidates st σ a x y).map (A.normalized st σ)).sum =
      (A.menu a).role st σ x y := by
  rw [endpointCandidates,sum_filter_as_ite]
  have eq : ((List.finRange (A.live st σ).length).map fun i=>
      if endpointHit a x y ((A.live st σ).get i) then A.normalized st σ i else 0).sum =
      A.observed st σ (fun z=>indicator (endpointHit a x y z)) := by
    unfold BulkProgram.observed
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (if endpointHit a x y ((A.live st σ).get i) then A.normalized st σ i else 0) =
      A.normalized st σ i*indicator (endpointHit a x y ((A.live st σ).get i))
    cases endpointHit a x y ((A.live st σ).get i) <;> simp [indicator,Rat.mul_zero,Rat.mul_one]
  rw [eq,A.over_jobs]
  have role : ∀ b : Fin j,(A.menu b).applyTo st σ (fun W=>indicator (endpointHit a x y ⟨b,W⟩)) =
      if b=a then (A.menu a).role st σ x y else 0 := by
    intro b
    by_cases h : b=a
    · subst b
      rw [ite_eq_left rfl]
      have e : (fun W : AtomRealization (F a)=>indicator (endpointHit a x y ⟨a,W⟩)) =
          (fun W=>indicator (fits (single (F a).free x.val y) W.tuple)) := by
        funext W
        simp only [endpointHit]
        exact congrArg indicator (realization_slot_word W x y).symm
      rw [e,(A.menu a).apply_pattern]
      rfl
    · rw [ite_eq_right h]
      have e : (fun W : AtomRealization (F b)=>indicator (endpointHit a x y ⟨b,W⟩)) = (fun _=>0) := by
        funext W
        simp [endpointHit,h,indicator]
      rw [e,(A.menu b).apply_zero]
  rw [List.map_congr_left (fun b _=>role b)]
  have e : (fun b : Fin j=>if b=a then (A.menu a).role st σ x y else 0) =
      (fun b : Fin j=>((A.menu a).role st σ x y)*indicator (decide (b=a))) := by
    funext b
    by_cases h : b=a <;> simp [h,indicator,Rat.mul_zero,Rat.mul_one]
  rw [e,observe_single_site]

end BulkProgram
end BHPT.AtomPrep.PinMerge
