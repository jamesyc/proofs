module
public import BHPT.TerminalPinFibreMoment

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

theorem fixed_unit_is_binary (x : Fin v) :
    ∀ f∈B.fixedScores (fun _ _=>1) x,∀ L,f.1.Legal L→f.2 L≤1 := by
  intro f hf L law
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hf
  exact B.fixed_credit_width h (fun _=>1) x L law 1 (fun _=>Nat.le_refl _)

/-- The fixed-host degree debit is priced on the literal original
joint allocation draw, with no resampling of positions. -/
theorem incoming_lower_event (x : Fin v) (cap : Nat) {q : Rat} (q0 : 0<q) (q1 : q≤1) :
    q^cap*PinSample.jointMean B.stock (fun L=>indicator (decide
      (PinSample.fibreSum ((B.fixedScores (fun _ _=>1) x).map Prod.snd) L<cap)))≤
      ((B.fixedScores (fun _ _=>1) x).map (fun f=>1+(q-1)*f.mean)).prod := by
  have r := PinSample.binary_fibre_lower (B.fixedScores (fun _ _=>1) x) q0 q1
    (B.fixed_unit_is_binary x) cap
  rwa [B.fixed_stock] at r

/-- Add the physical degree lower tests to the existing finite joint
allocation catalogue. The same legal injection discharges both. -/
theorem choose_incoming_with {β : Type} (T : List β) (test : β→List (List B.Copy)→Bool)
    (cap : Fin v→Nat) {q tol : Rat} (q0 : 0<q) (q1 : q≤1)
    (rare : ∀ t∈T,PinSample.jointMean B.stock (fun L=>indicator (test t L))≤tol)
    (tol0 : 0≤tol)
    (budget : ∀ x,0<cap x→((B.fixedScores (fun _ _=>1) x).map (fun f=>1+(q-1)*f.mean)).prod≤q^(cap x)*tol)
    (few : (((T.length+v:Nat):Rat)*tol)<1) :
    ∃ L,∃ paid : PinSample.Joint B.stock L,
      (∀ t∈T,test t L=false) ∧
      (∀ x,cap x≤PinSample.fibreSum ((B.fixedScores (fun _ _=>1) x).map Prod.snd) L) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) := by
  let C := T.map (Sum.inl (β:=Fin v))++(List.finRange v).map (Sum.inr (α:=β))
  let bad : β⊕Fin v→List (List B.Copy)→Bool :=
    fun t L=>match t with
    | .inl a=>test a L
    | .inr x=>decide (PinSample.fibreSum ((B.fixedScores (fun _ _=>1) x).map Prod.snd) L<cap x)
  have price : ∀ t∈C,PinSample.jointMean B.stock (fun L=>indicator (bad t L))≤tol := by
    intro t m
    cases t with
    | inl a =>
      apply rare
      rcases List.mem_append.mp m with m|m
      · obtain ⟨a',ma,e⟩ := List.mem_map.mp m
        exact Sum.inl.inj e ▸ ma
      · obtain ⟨_,_,e⟩ := List.mem_map.mp m
        cases e
    | inr x =>
      by_cases pos : 0<cap x
      · apply Rat.le_of_mul_le_mul_left _ (show 0<q^(cap x) from Rat.pow_pos q0)
        exact Rat.le_trans (B.incoming_lower_event x (cap x) q0 q1) (budget x pos)
      · have z : cap x=0 := by omega
        simp only [bad,z,Nat.not_lt_zero,decide_false,indicator,Bool.false_eq_true,ite_false,PinSample.joint_const]
        exact tol0
  have spare : (C.length:Rat)*tol<1 := by simpa only [C,List.length_append,List.length_map,List.length_finRange] using few
  obtain ⟨L,paid,passes⟩ := PinSample.joint_choose B.stock C bad price spare
  refine ⟨L,paid,?_,?_,B.allocated_provenance paid⟩
  · exact fun t m => passes (.inl t) (List.mem_append_left _ (List.mem_map.mpr ⟨t,m,rfl⟩))
  · intro x
    exact Nat.le_of_not_gt (of_decide_eq_false (passes (.inr x)
      (List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))))
end BHPT.AtomPrep.PinMerge.FrozenHubCopies
