module
public import BHPT.NibbleFractionalLocal
public import BHPT.NibbleTestDrift

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def factorWeight (a : Fin m→Rat) (f : Factor v m) (e : Fin m) : Rat :=
  a e*(f.value e-f.base)

theorem factorWeight_bound (a : Fin m→Rat) (f : Factor v m) (C : Rat)
    (a0 : ∀ e,0≤a e) (h : f.Boxed C) (e : Fin m) :
    (factorWeight a f e).abs≤2*C*a e := by
  have hf := (h.2.2 e).sub h.1
  have q := (Box.abs_self (a e)).mul hf
  rw [Rat.abs_of_nonneg (a0 e)] at q
  have a' := box_abs_le q
  change (factorWeight a f e).abs≤_ at a'
  have e' : a e*(C+C)=2*C*a e := by grind
  rwa [e'] at a'

theorem freeze_test_props (S : State G) (T : ProductTest v m) (B : Nat) (C : Rat)
    (shape : ∀ t∈T,t.length≤B ∧ (t.map Factor.site).Nodup)
    (box : ∀ t∈T,∀ f∈t,f.Boxed C) :
    (∀ t∈freezeTest S T,t.length≤B ∧ (t.map Factor.site).Nodup) ∧
    (∀ t∈freezeTest S T,∀ f∈t,f.frozen S) ∧
    (∀ t∈freezeTest S T,∀ f∈t,f.Boxed C) := by
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have q := shape u hu
    simpa only [List.length_map,List.map_map,Function.comp_def,Factor.freeze_site] using q
  · constructor
    · intro t ht f hf
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
      exact z.freeze_frozen S
    · intro t ht f hf
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
      exact z.freeze_box S C (box u hu z hz)

theorem freeze_hasSite (S : State G) (t : List (Factor v m)) (x : Fin v) :
    hasSite (t.map (Factor.freeze S)) x=hasSite t x := by
  simp only [hasSite,List.any_map,Function.comp_def,Factor.freeze_site]

theorem freeze_degree (S : State G) (T : ProductTest v m) (x : Fin v) :
    count (freezeTest S T) (fun t => hasSite t x)=count T (fun t => hasSite t x) := by
  simp only [count,freezeTest,List.filter_map,List.length_map,Function.comp_def,freeze_hasSite]

theorem freeze_cover (S : State G) (T : ProductTest v m) (U : List (Fin v))
    (h : ∀ t∈T,∀ f∈t,f.site∈U) :
    ∀ t∈freezeTest S T,∀ f∈t,f.site∈U := by
  intro t ht f hf
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
  simpa only [Factor.freeze_site] using h u hu z hz

def step_linear_loss (B : Nat) (C s lam β ξ : Rat) : Rat :=
    lam*(ξ+β*(2*C))+(B:Rat)*(2*C)*(1-s)*(1-s)

def step_pair_loss (s Pair : Rat) : Rat := (1-s)*(1-s)+8*Pair

/-- Summed scalar drift derived from original scores and the signed
tracked row condition. A frozen factor contributes no new motion or
extra quadratic debit. All constants are measured once for the current
round and need no product test independence. -/
theorem fractional_test_drift (S : State G) (a : Fin m→Rat) (T : ProductTest v m)
    (s lam β ξ Pair ε C : Rat) (B j : Nat) (rank : ∀ e,(G.support e).length=B)
    (s0 : 0<s) (s1 : s≤1) (lam0 : 0≤lam) (β0 : 0≤β) (ξ0 : 0≤ξ) (Pair0 : 0≤Pair) (C1 : 1≤C)
    (sDef : 1-s=lam*(1+β))
    (shape : ∀ t∈T,t.length≤B ∧ (t.map Factor.site).Nodup)
    (box : ∀ t∈T,∀ f∈t,f.Boxed C)
    (reference : ∀ t∈T,∀ f∈t,f.ref=originalObservation G a f)
    (stable : ∀ t∈T,∀ f∈t,StockRowInvariant S f.site (factorWeight a f) s B j ε)
    (rescale : ((j:Rat)*ε)/residualTime s B j≤ξ)
    (law : ∀ e,0≤calibratedMark S a lam (residualTime s B j) e ∧
       calibratedMark S a lam (residualTime s B j) e≤1)
    (rows : ∀ x,((markedPositions S [x]).map (calibratedMark S a lam (residualTime s B j))).sum≤1-s)
    (pair : ∀ x y,x≠y → pairMass (List.finRange m) (addressIncidence S)
      (calibratedMark S a lam (residualTime s B j)) x y≤Pair) :
    Box (expectation (roundLaw S (calibratedMark S a lam (residualTime s B j)) s)
      (addresses v m) (testScore S (freezeTest S T))-referenceTest (freezeTest S T))
      ((T.length:Rat)*driftAllowance B C (step_linear_loss B C s lam β ξ) (step_pair_loss s Pair)) := by
  let p := calibratedMark S a lam (residualTime s B j)
  have C0 : 0≤C := by grind
  have e0 : 0≤step_linear_loss B C s lam β ξ := by
    unfold step_linear_loss
    have q0 : 0≤1-s := by grind
    have D0 := Rat.mul_nonneg (by decide : (0:Rat)≤2) C0
    exact Rat.add_nonneg (Rat.mul_nonneg lam0 (Rat.add_nonneg ξ0 (Rat.mul_nonneg β0 D0)))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg D0) q0) q0)
  have pair0 : 0≤step_pair_loss s Pair := by
    have q0 : 0≤1-s := by grind
    exact Rat.add_nonneg (Rat.mul_nonneg q0 q0) (Rat.mul_nonneg (by decide) Pair0)
  obtain ⟨shape',frozen,box'⟩ := freeze_test_props S T B C shape box
  have result := test_drift S (freezeTest S T) B C (step_linear_loss B C s lam β ξ)
    (step_pair_loss s Pair) C1 e0 pair0 (roundLaw S p s)
    (fun a _ => calibrated_law S p s s0 law rows a) shape' frozen box' ?lin ?pairs
  · simpa only [freezeTest,List.length_map] using result
  case lin =>
    intro t ht f hf active
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
    have h : S.active z.site=true := by simpa only [Factor.freeze_site] using active
    rw [z.freeze_active S h]
    exact close_live_factor S z a B j rank C s lam β ξ ε C0 s0 s1 lam0 β0 sDef h
      (box u hu z hz) (reference u hu z hz) (stable u hu z hz) rescale law rows
  case pairs =>
    intro x y hx hy ne
    exact two_removals S ne hx hy p s Pair s0 Pair0 law (rows x) (rows y) (pair x y ne)

end BHPT.Nibble
