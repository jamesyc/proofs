module
public import BHPT.PathCaseMultiplicityFinal
public import BHPT.PathCaseBudgetB

@[expose] public section

/-! Physical odd routing observes every crop, not just the seven-crop
sublist employed by later matched E. Its endpoints survive Stage B. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.AtomPrep.Parity
variable {b m : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)}
  {C : Plans B} {I J : Exterior C b}
local notation "V" => Fin (hostOrder b)

theorem all_ticket_pairs_paid (same : J.image=I.image) (o x : V) {r : Nat}
    (cap : ∀ s t : V,s≠t→(tickets C).countP (actualPairHit I s t)≤r) :
    (OddActual.allEnds J).countP (fun e=>decide
      ((e.1=o ∧ e.2=x) ∨ (e.2=o ∧ e.1=x)))≤r := by
  rw [OddActual.transfer_ends I J same,OddActual.all_ends_eq,List.countP_map]
  change (tickets C).countP (fun a=>decide
      ((startAt I a=o ∧ stopAt I a=x) ∨ (stopAt I a=o ∧ startAt I a=x)))≤r
  by_cases ne : o=x
  · subst x
    have f : (fun a : Ticket C=>decide
      ((startAt I a=o ∧ stopAt I a=o) ∨ (stopAt I a=o ∧ startAt I a=o)))=
      (fun _=>false) := by
      funext a
      apply decide_eq_false
      intro bad
      have eq : OddActual.image I a.1 (a.2,false)=OddActual.image I a.1 (a.2,true) := by
        rcases bad with h|h
        · exact h.1.trans h.2.symm
        · exact h.2.trans h.1.symm
      have h := congrArg Prod.snd (OddActual.image_inj I a.1 eq)
      contradiction
    rw [f,List.countP_false]
    exact Nat.zero_le _
  · apply Nat.le_trans (List.countP_mono_left ?_) (cap o x ne)
    intro a _
    simp only [decide_eq_true_eq,actualPairHit,pairTest,endsAt,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq]
    rintro (⟨h,k⟩|⟨h,k⟩)
    · exact ⟨.inl h.symm,.inr k.symm⟩
    · exact ⟨.inr h.symm,.inl k.symm⟩

end BHPT.PathCase.StageG.CPanel
