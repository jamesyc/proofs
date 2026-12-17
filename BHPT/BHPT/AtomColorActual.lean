module
public import BHPT.AtomColorLottery
public import BHPT.NibblePotential

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {α : Type} [DecidableEq α]

structure VacancyState where
  protectedBit : Bool
  vacant : Bool
  protected_vacant : protectedBit=true→vacant=true

def ColorStock.byState (B : ColorStock c) (s : VacancyState) (j : Option (Fin c)) : Rat :=
  if s.protectedBit then indicator (decide (j=some B.terminal))
  else if s.vacant then B.full j else indicator (decide (j=none))

def ColorStock.alphabet (c : Nat) : List (Option (Fin c)) :=
  none::(List.finRange c).map some

theorem color_alphabet_nodup (c : Nat) : (ColorStock.alphabet c).Nodup := by
  unfold ColorStock.alphabet
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange c).imp (fun h e => h (Option.some.inj e))

theorem color_alphabet_mem (j : Option (Fin c)) : j∈ColorStock.alphabet c := by
  cases j <;> simp [ColorStock.alphabet]

theorem by_state_normalized (B : ColorStock c) (s : VacancyState) :
    (∀ j,0≤B.byState s j) ∧ ((ColorStock.alphabet c).map (B.byState s)).sum=1 := by
  have dirac j (jMem : j∈ColorStock.alphabet c) :
      (((ColorStock.alphabet c).map fun a => indicator (decide (a=j))).sum)=1 := by
    have E : ((ColorStock.alphabet c).filter (fun a => decide (a=j))).Perm [j] :=
      (List.perm_ext_iff_of_nodup ((color_alphabet_nodup c).filter _) (by simp)).mpr
        (fun a => by
          simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
          exact ⟨And.right,fun eq => ⟨eq.symm ▸ jMem,eq⟩⟩)
    have eq : (fun a => indicator (decide (a=j))) = fun a => if decide (a=j) then (1:Rat) else 0 := rfl
    rw [eq,←sum_filter_as_ite,rat_sum_perm E,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  by_cases p : s.protectedBit=true
  · unfold ColorStock.byState
    simp only [ite_eq_left p]
    exact ⟨fun _ => by unfold indicator; split <;> decide,dirac _ (color_alphabet_mem _)⟩
  · by_cases v : s.vacant=true
    · unfold ColorStock.byState
      simp only [ite_eq_right p,ite_eq_left v]
      exact color_lottery_valid B
    · unfold ColorStock.byState
      simp only [ite_eq_right p,ite_eq_right v]
      exact ⟨fun _ => by unfold indicator; split <;> decide,dirac _ (color_alphabet_mem _)⟩

theorem color_choice_identity (B : ColorStock c) (s : VacancyState) (a : Fin c) :
    B.byState s (some a)=
      indicator s.protectedBit*indicator (decide (a=B.terminal))+
      (indicator s.vacant-indicator s.protectedBit)*B.onOrdinary a := by
  cases h : s.protectedBit
  · cases q : s.vacant <;>
      simp [ColorStock.byState,ColorStock.full,h,q,indicator,Rat.zero_mul,Rat.zero_add] <;> grind
  · have q := s.protected_vacant h
    simp [ColorStock.byState,h,q,indicator,Rat.one_mul,Rat.sub_self,Rat.zero_mul,Rat.add_zero]

/-- Stable after averaging any earlier dependent pin experiment:
only the actual first moments of the protection and vacancy bits
are used. The protected bit need not be independent of vacancy. -/
theorem actual_color_marginal (B : ColorStock c) (p : α→Rat) (L : List α)
    (S : (α→Bool)→VacancyState) (v : Rat)
    (prot : expectation p L (fun ω => indicator (S ω).protectedBit)=B.protMass)
    (vac : expectation p L (fun ω => indicator (S ω).vacant)=v) (a : Fin c) :
    expectation p L (fun ω => B.byState (S ω) (some a))=B.achieved v a := by
  have eq : (fun ω => B.byState (S ω) (some a)) = fun ω =>
      indicator (decide (a=B.terminal))*indicator (S ω).protectedBit+
      B.onOrdinary a*(indicator (S ω).vacant-indicator (S ω).protectedBit) := by
    funext ω
    rw [color_choice_identity,Rat.mul_comm (indicator (S ω).protectedBit),Rat.mul_comm
      (indicator (S ω).vacant-indicator (S ω).protectedBit)]
  rw [eq,exp_add,exp_scale,exp_scale,expectation_sub,prot,vac]
  unfold ColorStock.achieved ColorStock.prepaid
  by_cases h : a=B.terminal <;> simp [indicator,h,Rat.mul_comm]

end BHPT.AtomPrep
