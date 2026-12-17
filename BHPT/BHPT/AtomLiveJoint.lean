module
public import BHPT.AtomLiveConcreteCredit

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

def AtomTupleForecast.colorCredit (J : AtomTupleForecast v g c) : Rat×Rat :=
  (((J.tags.length*2*v^(J.free-1):Nat):Rat)*J.range,
    ((v^J.free*(J.tags.length*(c+1)):Nat):Rat)*J.range)

def AtomTupleForecast.mergeCredit (J : AtomTupleForecast v g c) (n d D : Nat) : Rat×Rat :=
  (((J.tags.length*(2*(D+1)^(2*(n*(d+1))+1))*v^(J.free-1):Nat):Rat)*J.range,
    ((v^J.free*(J.tags.length*(2^n*(copyConeBudget (2^n) n d*(2*2^n)))):Nat):Rat)*J.range)

def TupleCreditFits (Q : Nat) (u : Rat×Rat) : Prop :=
  u.1≤1/(Q:Rat)∧u.1*u.2≤1/(Q:Rat)

private theorem append_sample_envelopes {α ι : Type} [DecidableEq α] (Q : Nat)
    (L : List α) (p : α→Rat) (law : ∀ a∈L,0≤p a∧p a≤1)
    (J : List ι) (rows : ι→List (RangedRead α)) (credit : ι→Rat×Rat)
    (width : ∀ t∈J,∀ x,addressWidth (rows t) x≤(credit t).1)
    (total : ∀ t∈J,rangeTotal L (rows t)≤(credit t).2)
    (fit : ∀ t∈J,TupleCreditFits Q (credit t)) :
    (∀ t∈J,∀ a∈L,HasWidth (scoreOf (rows t)) a (addressWidth (rows t) a)∧
      addressWidth (rows t) a≤1/(Q:Rat)) ∧
    (∀ t∈J,(L.map (fun a => p a*addressWidth (rows t) a*addressWidth (rows t) a)).sum≤1/(Q:Rat)) := by
  constructor
  · intro t ht a _
    exact ⟨read_score_spread _ _,Rat.le_trans (width t ht a) (fit t ht).1⟩
  · intro t ht
    by_cases h : L=[]
    · subst L
      change (0:Rat)≤1/(Q:Rat)
      by_cases z : Q=0
      · simp [z,Rat.div_def,Rat.inv_zero]
      · have p := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero z)
        simpa only [Rat.div_def,Rat.one_mul] using Rat.le_of_lt (Rat.inv_pos.mpr p)
    · obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil L h
      have c0 : 0≤(credit t).1 := Rat.le_trans (address_width_nonneg _ a) (width t ht a)
      have m := raw_read_squared_credit L p (rows t) (credit t).1
        (fun z hz => (law z hz).2) (fun z _ => width t ht z)
      exact Rat.le_trans m (Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left (total t ht) c0) (fit t ht).2)

/-- One joint realization of the true dyadic merge and of the
post-merge colors. The data are exactly the two concrete read
budgets, a polynomial number of rows, and the promised distinct
color ports within each legal tuple. The target uses their
conditional mean in the full merge experiment, not independent
vacancies guessed from mean densities. -/
theorem choose_live_atom_tuple_rows (maxTests : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀,∀ {v g c : Nat}
      (B : NativeBank v g) (home : Fin g→Fin v→Prop) (_names : B.named home)
      (E : Name v g→List (Name v g)) (D : Nat)
      (_cover : ∀ {x y},hubIncidence home x y→y∈E x) (_cap : ∀ x,(E x).length≤D)
      (n d : Nat) (s : Rat) (_s0 : 0≤s) (_s1 : s≤1) (keep : NativePort v g→Bool)
      (stock : NativePort v g→ColorStock c) (U : List (NativePort v g)) (_nd : U.Nodup)
      (J : List (AtomTupleForecast v g c)) (_count : J.length≤Q^maxTests)
      (_colorFit : ∀ T∈J,TupleCreditFits Q T.colorCredit)
      (_mergeFit : ∀ T∈J,TupleCreditFits Q (T.mergeCredit n d D))
      (_valid : ∀ j∈J,∀ T∈labelTuples v j.free,j.legal T=true→∀ u∈j.tagsAt T,u.1∈U)
      (_distinct : ∀ j∈J,∀ T∈labelTuples v j.free,j.legal T=true→((j.tagsAt T).map Prod.fst).Nodup),
      ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock U),
        ∀ j∈J,Box
          (scoreOf (j.colorRows stock (fun u => B.portState n d keep u ω)) σ-
            expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
              (scoreOf (j.mergeRows B n d keep stock))) (2*δ) := by
  obtain ⟨Q₀,choose⟩ := TerminalMoments.initial_terminal_sample maxTests 1 δ (by decide) δ0
  refine ⟨Q₀,?_⟩
  intro Q big v g c B home names E D cover cap n d s s0 s1 keep stock U nd J count Cf Mf valid distinct
  let L := planAddresses (B.prepared n keep).colored.length n
  let MR := fun t : AtomTupleForecast v g c => t.mergeRows B n d keep stock
  have pM : ∀ a∈L,0≤planProb s a ∧ planProb s a≤1 := fun a _ => tagged_law s s0 s1 a.2
  have m := append_sample_envelopes Q L (planProb s) pM J MR
    (fun t => t.mergeCredit n d D)
    (fun t _ x => t.merge_width_bound B home names n d keep stock E D cover cap x)
    (fun t _ => t.merge_total_bound B n d keep stock) Mf
  obtain ⟨ω,hω,testM⟩ := choose Q big L (planProb s) J (fun t => scoreOf (MR t)) (fun t => addressWidth (MR t))
    (plan_addresses_nodup ..) pM count m.1 m.2
  let st := fun u => B.portState n d keep u ω
  let A := colorTapeAddresses stock U
  let CR := fun t : AtomTupleForecast v g c => t.colorRows stock st
  have pC : ∀ a∈A,0≤colorTapeProb stock a ∧ colorTapeProb stock a≤1 :=
    fun a _ => color_tape_probability stock a
  have c := append_sample_envelopes Q A (colorTapeProb stock) pC J CR
    (fun t => t.colorCredit) (fun t _ x => t.color_width_bound stock st x)
    (fun t _ => t.color_total_bound stock st U nd) Cf
  obtain ⟨σ,hσ,testC⟩ := choose Q big A (colorTapeProb stock) J (fun t => scoreOf (CR t)) (fun t => addressWidth (CR t))
    (color_tape_addresses_nodup stock U nd) pC count c.1 c.2
  refine ⟨ω,hω,σ,hσ,?_⟩
  intro j hj
  have mc := testM j hj
  have cc := testC j hj
  have e : expectation (colorTapeProb stock) A (scoreOf (CR j))=scoreOf (MR j) ω :=
    j.actual_color_to_merge B n d keep stock U nd (valid j hj) (distinct j hj) ω
  rw [e] at cc
  change Box (scoreOf (CR j) σ - expectation (planProb s) L (scoreOf (MR j))) (2*δ)
  exact ⟨by have x := mc.1; have y := cc.1; grind,by have x := mc.2; have y := cc.2; grind⟩

end BHPT.AtomPrep.PinMerge
