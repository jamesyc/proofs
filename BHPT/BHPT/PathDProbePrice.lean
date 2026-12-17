module
public import BHPT.PathDProbe

@[expose] public section

/-! Exact count and expectation at every inspected address, including
negative observations on ineligible pairs. -/
namespace BHPT.PathCase.DPair
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments Engine

variable {j b s t : Nat}

namespace Probe
variable (Q : Probe s t) (H : Grid j b s t) (E : Fin j → List (Fin b))

def prob (m : Fin j → Rat) (a : Address j b) :=
  if a.2∈E a.1 then rowLaw E m a else 0

def mean (m : Fin j → Rat) :=
  ((List.finRange s).map fun i => if Q.gate i then
    (Q.flags.map fun p => prescribedWeight (prob E m (H.addr i p.1)) (some p.2)).prod
      else 0).sum

theorem raw_iff (ω : Address j b→Bool) (i : Fin s) :
    Q.read H (chosen (sample E ω)) i=true ↔ Q.valid H E i=true ∧ takes (Q.asks H E i) ω=true := by
  simp only [read,valid,asks,takes,Bool.and_eq_true,List.all_eq_true,List.mem_map,
    List.mem_filter,beq_iff_eq,validBit,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨g,h⟩
    refine ⟨⟨g,?_⟩,?_⟩
    · intro p hp
      by_cases hE : (H.addr i p.1).2∈E (H.addr i p.1).1
      · exact .inl (decide_eq_true hE)
      · have hh := h p hp
        simp [chosen,sample,hE] at hh
        exact .inr hh
    · rintro _ ⟨p,⟨hp,e⟩,rfl⟩
      have hh := h p hp
      rw [sample_chosen _ _ _ (of_decide_eq_true e)] at hh
      exact hh.symm
  · rintro ⟨⟨g,v⟩,h⟩
    refine ⟨g,?_⟩
    intro p hp
    by_cases hE : (H.addr i p.1).2∈E (H.addr i p.1).1
    · rw [sample_chosen _ _ _ hE]
      exact (h (H.addr i p.1,p.2) ⟨p,⟨hp,decide_eq_true hE⟩,rfl⟩).symm
    · have miss := (v _ hp).resolve_left (fun e => hE (of_decide_eq_true e))
      simp [chosen,sample,hE,miss]

theorem raw (N : Nat) (ω : Address j b→Bool) :
    score (Q.cells H E N) ω = (N:Rat)⁻¹ * (Q.count H (chosen (sample E ω)):Rat) := by
  unfold score count cells
  rw [List.map_map,List.countP_eq_length_filter]
  have term (i) : (Q.cell H E N i).score ω =
      if Q.read H (chosen (sample E ω)) i then (N:Rat)⁻¹ else 0 := by
    simp only [cell,TestTerm.score,weight,indicator,Q.raw_iff H E ω i]
    by_cases h : Q.valid H E i=true <;> by_cases k : takes (Q.asks H E i) ω=true <;> simp [h,k]
  have a := sum_filter_as_ite (List.finRange s) (Q.read H (chosen (sample E ω)))
    (fun _ => (N:Rat)⁻¹)
  rw [rat_sum_const,Rat.mul_comm] at a
  simp only [Function.comp_def,term]
  exact a.symm

private theorem law (m : Fin j → Rat) (i : Fin s) (F : List (Fin t × Bool)) :
    (F.map fun p => prescribedWeight (prob E m (H.addr i p.1)) (some p.2)).prod =
    if F.all (fun p => available H E i p.1 || !p.2) then
      ((F.filter fun p => available H E i p.1).map fun p =>
        prescribedWeight (rowLaw E m (H.addr i p.1)) (some p.2)).prod else 0 := by
  induction F with
  | nil => simp
  | cons p F ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.all_cons,List.filter_cons]
    rcases p with ⟨x,_|_⟩ <;> by_cases he : (H.addr i x).2∈E (H.addr i x).1 <;>
      simp [available,he,prob,prescribedWeight] <;> split <;> simp [show (1:Rat)-0=1 by grind only]

theorem expected (N : Nat) (m : Fin j→Rat) :
    forecast (rowLaw E m) (Q.cells H E N) = (N:Rat)⁻¹ * Q.mean H E m := by
  unfold forecast cells mean
  rw [List.map_map,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,cell,weight,valid,asks,List.map_map,law H E m i Q.flags]
  by_cases a : Q.gate i=true <;>
    by_cases b : Q.flags.all (fun p => available H E i p.1 || !p.2)=true <;> simp [a,b]

end Probe
end BHPT.PathCase.DPair
