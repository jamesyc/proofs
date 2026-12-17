module
public import BHPT.SmallCoreBlockSampleRun

@[expose] public section

/-! The expanding sample and later missed-host charges now read the
same actual capped chronological run. Preserve the entire list of
entered states and the final original-core payment property. -/
namespace BHPT.SmallCore.BlockEligibility.Chronology
open SafePairs
variable {F : Family b} {r p : Nat}

theorem state_extends_trans {A B C : State F} (h : A.Extends B) (g : B.Extends C) : A.Extends C :=
  ⟨fun i _ ha => g.occupied i (h.occupied i ha),fun _ ha => g.reserved (h.reserved ha)⟩

namespace Trace
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {S endS : Ledger F r} {L : List (Task F p r)} {tr : List (Fin b)}

theorem final_extends (R : Trace P mode S L tr endS) : S.block.Extends endS.block := by
  induction R with
  | done _ => exact ⟨fun _ _ h => h,fun _ h => h⟩
  | step initial t L legal a tr dest rem ih =>
    exact state_extends_trans (one P mode initial t legal a).recorded.retains ih

theorem original_charges (R : Trace P mode S L tr endS) :
    ∃ C : List (Charge F), C.length=L.length ∧
      (∀ c∈C,c.before.Extends endS.block) ∧
      ∀ i,rowMass C (fun s => s.guestFee i)=SampleFactorial.guestMass (L.map Task.read) i := by
  induction R with
  | done _ => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | step initial t L legal a tr dest rem ih =>
    obtain ⟨C,len,prior,stock⟩ := ih
    let c : Charge F := ⟨initial.block,t.read.guest,t.original,t.read.weight,t.read.weight0⟩
    have h := state_extends_trans (one P mode initial t legal a).recorded.retains rem.final_extends
    refine ⟨c::C,by simp [len],fun s hs => ?_,?_⟩
    · rcases List.mem_cons.mp hs with same | hp
      · subst s
        exact h
      · exact prior s hp
    · intro i
      have eq : c.guestFee i=if t.read.guest=i then t.read.weight else 0 := rfl
      unfold SampleFactorial.guestMass
      change c.guestFee i+rowMass C (fun s => s.guestFee i)=_
      rw [eq,stock]
      rfl

end Trace

theorem exact_expanding_run (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (I : Ledger F r→List (Task F p r)→Prop)
    (available : ∀ S t L,I S (t::L)→ready P mode S t)
    (preserve : ∀ S t L (ok : ready P mode S t) (a : {x // x∈options P mode S t}),
      I S (t::L)→I (next P mode S t ok a) L)
    (S : Ledger F r) (L : List (Task F p r)) (initial : I S L)
    (paid : S.block.Reserved) (unique : S.block.DistinctOriginal)
    (A σ ζ : Rat) (aLarge : 2560≤A) (σ0 : 0<σ) (ζ0 : 0≤ζ) (tiny : ζ≤σ/1000000000) (b0 : 0<b)
    (perGuest : ∀ i,A≤SampleFactorial.guestMass (L.map Task.read) i ∧
      SampleFactorial.guestMass (L.map Task.read) i≤(101:Rat)/100*A)
    (smallFloor : ∀ j,(b:Rat)≤23000*(P.minDenom j:Rat))
    (largeFloor : ∀ j,(99:Rat)/100*σ*(P.poolSize j:Rat)≤(P.minDenom j:Rat))
    (cellPay : ∀ i j,SampleFactorial.siteMass (L.map Task.read) i j≤
      (1001:Rat)/1000*A*(P.poolSize j:Rat)/(b:Rat))
    (rectangles : ∀ (X Y : List (Fin b)),X.Nodup→Y.Nodup→∀ j,
      rowMass X (fun i => SampleFactorial.hitCountIn P i j Y)≤
        σ*(X.length:Rat)*((P.inPool j Y).length:Rat)+ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)) :
    ∃ tr endS,Trace P mode S L tr endS ∧ I endS [] ∧ endS.block.Reserved ∧ endS.block.DistinctOriginal ∧
      ∀ (X Y : List (Fin b)),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
        (1:Rat)/5*A*(X.length:Rat)≤(SampleFactorial.originalHits (L.map Task.read) tr X
          (SampleFactorial.complementary Y)).sum := by
  obtain ⟨R,fit,acts⟩ := actual_tree P mode I available preserve S L initial
  obtain ⟨tr,live,expands⟩ := SampleFactorial.native_sample_expansion P R (L.map Task.read) fit
    A σ ζ aLarge σ0 ζ0 tiny b0 perGuest smallFloor largeFloor cellPay rectangles
  obtain ⟨endS,trace,invar⟩ := acts tr live
  have source := trace.paid_originals paid unique
  exact ⟨tr,endS,trace,invar,source.1,source.2,expands⟩

end BHPT.SmallCore.BlockEligibility.Chronology
