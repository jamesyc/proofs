module
public import BHPT.NibbleFrozen
public import BHPT.MixedDrift

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

/-- Only initially active factors count toward the pair remainder. Frozen
factors contribute their past values to products without creating dummy
joint removals at every later round. The old pair ledger is kept unchanged. -/
theorem persistent_remainder (S : State G) (T : List (Factor v m)) (h : ∀ f∈T,f.frozen S)
    (nd : (T.map Factor.site).Nodup) (p : Address v m→Rat)
    (law : ∀ a∈addresses v m,0≤p a ∧ p a≤1)
    (C Q : Rat) (C0 : 0≤C) (Q0 : 0≤Q)
    (boxed : ∀ f∈T,f.Boxed C)
    (pairs : ∀ x y,S.active x=true → S.active y=true → x≠y →
      expectation p (addresses v m) (fun ω => indicator (!liveAfter S x ω && !liveAfter S y ω))≤Q) :
    Box (expectation p (addresses v m) (fun ω => remainder (roundDeltas S ω T h)))
      (2*((T.length:Rat)+1)*C^T.length*(T.length:Rat)*(T.length:Rat)*Q) := by
  let X := (T.map Factor.site).filter S.active
  let H := 2*((T.length:Rat)+1)*C^T.length
  have H0 : 0≤H := Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (Rat.add_nonneg Rat.natCast_nonneg (by decide))) (Rat.pow_nonneg C0)
  have ndX := nd.filter S.active
  have point (ω : Address v m→Bool) :
      Box (remainder (roundDeltas S ω T h)) (H*removedPairs S X ω) := by
    obtain ⟨_,_,sz,n,range⟩ := roundDeltas_specs S T h ω
    have ob := product_remainder_box (roundDeltas S ω T h) C (range C boxed)
    have e : count (T.map Factor.site) (changedNow S ω) =
        count X (fun x => !liveAfter S x ω) := by
      unfold count X
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro x _
      change (S.active x && !liveAfter S x ω)=(!liveAfter S x ω && S.active x)
      exact Bool.and_comm ..
    rw [sz,n,e] at ob
    have larger : (if 2≤count X (fun x => !liveAfter S x ω) then H else 0) ≤
        H*removedPairs S X ω := by
      split
      · have enough := removedPairs_one S X ndX ω ‹_›
        simpa using (Rat.mul_le_mul_of_nonneg_left enough H0)
      · exact Rat.mul_nonneg H0 (removedPairs_nonneg S X ω)
    exact ob.enlarge larger
  have hi := exp_mono p _ law _ _ (fun ω => (point ω).2)
  have lo := exp_mono p _ law _ _ (fun ω => (point ω).1)
  rw [exp_scale] at hi
  have e : (fun ω => -(H*removedPairs S X ω)) =
      (fun ω => (-H)*removedPairs S X ω) := funext (fun ω => by grind)
  rw [e,exp_scale] at lo
  have edge := pair_probability_sum S X p Q Q0 (fun x hx y hy ne =>
    pairs x y (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2 ne)
  have len : (X.length:Rat)≤(T.length:Rat) := Rat.natCast_le_natCast.mpr (by
    unfold X
    simpa only [List.length_map] using List.length_filter_le S.active (T.map Factor.site))
  have sq := RatBounds.square_mono Rat.natCast_nonneg len
  have eq : ((X.length:Rat)*(X.length:Rat))*Q≤((T.length:Rat)*(T.length:Rat))*Q :=
    Rat.mul_le_mul_of_nonneg_right sq Q0
  have paid := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans edge eq) H0
  change Box _ (H*(T.length:Rat)*(T.length:Rat)*Q)
  exact ⟨by grind,by grind⟩

/-- One mixed product's actual conditional drift. No assumption of
independent assignments at its factors is present. -/
theorem persistent_product_drift (S : State G) (T : List (Factor v m)) (h : ∀ f∈T,f.frozen S)
    (nd : (T.map Factor.site).Nodup) (p : Address v m→Rat)
    (law : ∀ a∈addresses v m,0≤p a ∧ p a≤1)
    (C E Q : Rat) (C0 : 0≤C) (Q0 : 0≤Q)
    (boxed : ∀ f∈T,f.Boxed C)
    (linear : ∀ f∈T,S.active f.site=true →
      Box (expectation p (addresses v m) (f.read S)-f.ref) E)
    (E0 : 0≤E)
    (pairs : ∀ x y,S.active x=true → S.active y=true → x≠y →
      expectation p (addresses v m) (fun ω => indicator (!liveAfter S x ω && !liveAfter S y ω))≤Q) :
    Box (expectation p (addresses v m) (termScore S T)-referenceProduct T)
      ((T.length:Rat)*C^(T.length-1)*E+
       2*((T.length:Rat)+1)*C^T.length*(T.length:Rat)*(T.length:Rat)*Q) := by
  have first := linear_deltas_mean S T h p C E (fun f hf => ⟨(boxed f hf).2.1,by
    cases a : S.active f.site
    · have e : f.read S=(fun _ => f.ref) := funext (f.read_inactive S (h f hf) a)
      rw [e,exp_const,Rat.sub_self]
      exact ⟨by grind,E0⟩
    · exact linear f hf a⟩)
  have rest := persistent_remainder S T h nd p law C Q C0 Q0 boxed pairs
  have e : expectation p (addresses v m) (termScore S T)-referenceProduct T =
      expectation p (addresses v m) (fun ω => firstOrder (roundDeltas S ω T h)) +
      expectation p (addresses v m) (fun ω => remainder (roundDeltas S ω T h)) := by
    rw [←exp_add,←exp_const p (addresses v m) (referenceProduct T),←expectation_sub]
    apply congrArg (expectation p (addresses v m))
    funext ω
    obtain ⟨bf,af,_⟩ := roundDeltas_specs S T h ω
    rw [←bf,←af]
    unfold remainder
    grind
  rw [e]
  exact first.add rest

end BHPT.Nibble
