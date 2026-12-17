module
public import BHPT.AtomLiveForecast

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

def AtomTupleForecast.predictedTaggedMass (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (n : Nat) (stock : NativePort v g→ColorStock c)
    (U : List (NativePort v g)) (p : NativePort v g→Rat) : Rat :=
  ((labelTuples v J.free).map (fun T => if J.legal T then J.weight T*
    ((J.tagsAt T).map (fun u => expectation p U (nativeColorForecast B n u.1 (stock u.1) u.2))).prod else 0)).sum

/-- One real sample of all three layers for finitely many native
variable-tuple tests: protection, pin-merge and final palette
coins. The explicit error includes the finite merge loss.
Legal tests, literal dimension bounds and the shown deterministic
read credits are hypotheses; statistical conclusions are not. -/
theorem choose_fully_realized_tag_rows (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀,∀ {v g c : Nat}
      (B : NativeBank v g) (home : Fin g→Fin v→Prop) (_names : B.named home)
      (E : Name v g→List (Name v g)) (D : Nat)
      (_cover : ∀ {x y},hubIncidence home x y→y∈E x) (_degree : ∀ x,(E x).length≤D)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat)
      (_s0 : 0≤s) (_s1 : s≤1) (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (_e0 : 0≤e) (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (U : List (NativePort v g)) (_nd : U.Nodup)
      (p : NativePort v g→Rat) (_pB : ∀ a∈U,0≤p a∧p a≤1)
      (J : List (AtomTupleForecast v g c)) (_count : J.length≤Q^K)
      (M : Rat) (_M0 : 0≤M) (_v0 : 0<v)
      (_cal : ∀ j∈J,((v^j.free:Nat):Rat)*j.range≤M)
      (_outerFit : ∀ j∈J,TupleCreditFits Q (j.widthCap D M,j.totalCap D M))
      (_mergeFit : ∀ j∈J,TupleCreditFits Q (j.mergeCredit n d D))
      (_colorFit : ∀ j∈J,TupleCreditFits Q j.colorCredit)
      (_valid : ∀ j∈J,∀ T∈labelTuples v j.free,j.legal T=true→∀ u∈j.tagsAt T,u.1∈U)
      (_readAll : ∀ j∈J,∀ T∈labelTuples v j.free,j.legal T=true→
        ∀ u∈j.tagsAt T,nativeForecastNeighborhood B u.1⊆U)
      (_distinct : ∀ j∈J,∀ T∈labelTuples v j.free,j.legal T=true→((j.tagsAt T).map Prod.fst).Nodup)
      (_far : ∀ j∈J,∀ T∈labelTuples v j.free,j.legal T=true→(j.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes U,∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock U),∀ j∈J,Box
          (scoreOf (j.colorRows stock (fun u => B.portState n d keep u ω)) σ-
            j.predictedTaggedMass B n stock U p)
          (3*δ+((v^j.free:Nat):Rat)*(j.range*((j.tags.length:Rat)*e))) := by
  obtain ⟨Q₁,early⟩ := choose_outer_tuple_forecasts K δ δ0
  obtain ⟨Q₂,late⟩ := choose_live_atom_tuple_rows K δ δ0
  refine ⟨max Q₁ Q₂,?_⟩
  intro Q big v g c B home names E D cover degree n d n0 s lo e s0 s1 lo0 lo1 e0 gain stock U nd
    p pB J count M M0 v0 cal outerFit mergeFit colorFit valid readAll distinct far
  obtain ⟨keep,ha,R₁⟩ := early Q (Nat.le_trans (Nat.le_max_left ..) big)
    B home names E cover D degree U nd p pB n stock J M M0 v0 count cal outerFit
  obtain ⟨ω,hb,σ,hc,R₂⟩ := late Q (Nat.le_trans (Nat.le_max_right ..) big)
    B home names E D cover degree n d s s0 s1 keep stock U nd J count colorFit mergeFit valid distinct
  refine ⟨keep,ha,ω,hb,σ,hc,?_⟩
  intro j hj
  have w := j.conditional_forecast_close B home names n d s lo e s0 s1 lo0 lo1 e0 gain keep stock (far j hj)
  have sep (T : List (Fin v)) (ht : T∈labelTuples v j.free) (ok : j.legal T=true) :
      (j.tagsAt T).Pairwise fun u z => ¬PairWithin (hubIncidence home) 4
        (atomPair (literalPort u.1)) (atomPair (literalPort z.1)) :=
    (far j hj T ht ok).imp (fun h b => h (pair_widen (by
      have p : 0<n*(d+1) := Nat.mul_pos n0 (Nat.succ_pos d)
      omega) b))
  have ideal := j.outer_mean_product B home names n stock U nd p (readAll j hj) sep
  have h := (R₂ j hj).add (w.add (R₁ j hj))
  rw [ideal] at h
  unfold AtomTupleForecast.predictedTaggedMass
  exact ⟨by have b := h.1; grind,by have b := h.2; grind⟩

end BHPT.AtomPrep.PinMerge
