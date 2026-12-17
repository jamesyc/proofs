module
public import BHPT.AtomColorPinDisjoint

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {l r c : Nat}

theorem coin_address_mean {α : Type} [DecidableEq α] (L : List α) (p : α→Rat) (nd : L.Nodup)
    (u : α) (h : u∈L) :
    expectation p L (fun w => indicator (w u))=p u := by
  have v := joint_event p L [(u,true)] nd (by simp) (fun x t => (List.mem_singleton.mp t).symm ▸ h)
  have e : (fun w => indicator (takes [(u,true)] w))=(fun w => indicator (w u)) := by
    funext w
    cases q : w u <;> simp [takes,validBit,q]
  rw [e] at v
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,prescribedWeight,Rat.mul_one] using v

theorem indicator_complement (b : Bool) : indicator (!b)=1-indicator b := by
  cases b <;> simp [indicator] <;> grind

noncomputable def PinBank.conditionalVacancy (B : PinBank l r) (n d : Nat) (s : Rat)
    (keep : Port l r→Bool) (u : Port l r) : Rat :=
  expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
    (fun ω => indicator (B.portState n d keep u ω).vacant)

theorem PinBank.vacancy_exact (B : PinBank l r) (n d : Nat) (s : Rat)
    (keep : Port l r→Bool) (u : Port l r) :
    B.conditionalVacancy n d s keep u=
      1-B.conditionalOccupancy n d s (fun e => decide (touch u e)) keep := by
  unfold PinBank.conditionalVacancy PinBank.conditionalOccupancy PinBank.portState chosenPinMean groupOccupied
  simp only [indicator_complement,expectation_sub,exp_const]

noncomputable def PinBank.conditionalColor (B : PinBank l r) (n d : Nat) (s : Rat)
    (keep : Port l r→Bool) (u : Port l r) (S : ColorStock c) (a : Fin c) : Rat :=
  expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
    (fun ω => S.byState (B.portState n d keep u ω) (some a))

theorem PinBank.inner_color_identity (B : PinBank l r) (n d : Nat) (s : Rat)
    (keep : Port l r→Bool) (u : Port l r) (S : ColorStock c) (a : Fin c) :
    B.conditionalColor n d s keep u S a=
      indicator (decide (a=S.terminal))*indicator (!(keep u))+
      S.onOrdinary a*(B.conditionalVacancy n d s keep u-indicator (!(keep u))) := by
  have p (ω : PlanAddress (B.prepared n keep).colored.length→Bool) :
      (B.portState n d keep u ω).protectedBit= !(keep u) := rfl
  have eq : (fun ω => S.byState (B.portState n d keep u ω) (some a)) =
      (fun ω => indicator (decide (a=S.terminal))*indicator (!(keep u))+
        S.onOrdinary a*(indicator (B.portState n d keep u ω).vacant-indicator (!(keep u)))) := by
    funext ω
    rw [color_choice_identity,p ω,Rat.mul_comm (indicator (!(keep u)))]
    rw [Rat.mul_comm (indicator (B.portState n d keep u ω).vacant-indicator (!(keep u)))]
  unfold PinBank.conditionalColor PinBank.conditionalVacancy
  rw [eq,exp_add,exp_const,exp_scale,expectation_sub,exp_const]

/-- The actual composed experiment realizes the vacancy forecast
formula. Protection is a distinct outer bit and a protected port
cannot have a selected pin, proved from its exact zero copy count. -/
theorem PinBank.composed_color_identity (B : PinBank l r) (n d : Nat) (s sProt : Rat)
    (U : List (Port l r)) (nd : U.Nodup) (u : Port l r) (h : u∈U)
    (S : ColorStock c) (prot : S.protMass=1-sProt) (a : Fin c) :
    expectation (fun _ => sProt) U (fun keep => B.conditionalColor n d s keep u S a)=
      S.achieved (1-expectation (fun _ => sProt) U
        (B.conditionalOccupancy n d s (fun e => decide (touch u e)))) a := by
  have e :
      (fun keep => B.conditionalColor n d s keep u S a)=fun keep =>
        indicator (decide (a=S.terminal))*indicator (!(keep u))+
        S.onOrdinary a*(B.conditionalVacancy n d s keep u-indicator (!(keep u))) :=
    funext (fun w => B.inner_color_identity n d s w u S a)
  have q : (fun keep => B.conditionalVacancy n d s keep u) =
      fun keep => 1-B.conditionalOccupancy n d s (fun e => decide (touch u e)) keep :=
    funext (fun w => B.vacancy_exact n d s w u)
  have protProb : expectation (fun _ => sProt) U (fun w => indicator (!(w u)))=S.protMass := by
    simp only [indicator_complement,expectation_sub,exp_const,coin_address_mean U _ nd u h,prot]
  rw [e,exp_add,exp_scale,exp_scale,expectation_sub,protProb,q,expectation_sub,exp_const]
  unfold ColorStock.achieved ColorStock.prepaid
  by_cases eq : a=S.terminal <;> simp [eq,indicator,Rat.mul_comm]

theorem PinBank.composed_color_error (B : PinBank l r) (n d : Nat) (s sProt : Rat)
    (U : List (Port l r)) (nd : U.Nodup) (u : Port l r) (h : u∈U)
    (S : ColorStock c) (prot : S.protMass=1-sProt) (a : Fin c) (err : Rat) (e0 : 0≤err)
    (bound : -err≤(1-expectation (fun _ => sProt) U
        (B.conditionalOccupancy n d s (fun e => decide (touch u e))))-S.idealVacant ∧
        (1-expectation (fun _ => sProt) U (B.conditionalOccupancy n d s (fun e => decide (touch u e))))-
          S.idealVacant≤err) :
    -err≤expectation (fun _ => sProt) U (fun keep => B.conditionalColor n d s keep u S a)-S.wanted a ∧
      expectation (fun _ => sProt) U (fun keep => B.conditionalColor n d s keep u S a)-S.wanted a≤err := by
  have rule := B.composed_color_identity n d s sProt U nd u h S prot a
  change _≤_ ∧ _≤_
  rw [rule]
  exact color_error_bound S a _ err e0 bound

end BHPT.AtomPrep.PinMerge
