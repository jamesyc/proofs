module
public import BHPT.AtomSampleNaturalScale
public import BHPT.AtomRosterPinOdd

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

abbrev allNativePorts (v g : Nat) : List (NativePort v g) :=
  addresses (slotTable g v).length (Edge.complete v).length

/-- The three-layer averaging rule with the supplied actual roster.
Polynomially many rows and the concrete polylog geometry imply all
read-credit bounds; no additional width/variance hypotheses are used.
The still-genuine inputs are the row coefficient scales, separation of
the tested tags, and the finite survival factor for the merge plan. -/
theorem realize_roster_tuple_tests (K C j : Nat) (C0 : 0<C) (δ : Rat) (δ0 : 0<δ) :
    ∃ v₀ : Nat,∀ {v g c : Nat},v≥v₀→
      ∀ (H : List (HubPlacement v g)) (B : NativeBank v g) (_names : B.named (rosterHome H))
      (D : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat)
      (_s0 : 0≤s) (_s1 : s≤1) (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (_e0 : 0≤e) (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat)
      (_pB : ∀ a,0≤p a∧p a≤1)
      (J : List (AtomTupleForecast v g c)) (_count : J.length≤v^K) (M : Nat) (_M0 : 0<M)
      (_cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤(M:Rat))
      (_poly : let z := C*(v.log2.log2+1)^j
        c+1≤2^z ∧ D+1≤2^z ∧ n≤z ∧ d+1≤z ∧ M≤2^z ∧ (∀ t∈J,t.tags.length+1≤2^z))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock (allNativePorts v g)),∀ t∈J,Box
          (scoreOf (t.colorRows stock (fun u => B.portState n d keep u ω)) σ-
            t.predictedTaggedMass B n stock (allNativePorts v g) p)
          (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e))) := by
  obtain ⟨Q₀,choose⟩ := choose_fully_realized_tag_rows (8*K) δ δ0
  obtain ⟨lo₀,ts⟩ := eventual_sample_scale Q₀
  obtain ⟨am₀,xs⟩ := eventual_actual_bulk_read_amplifier C j C0
  refine ⟨max 16 (max lo₀ am₀),?_⟩
  intro v g c order H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain stock p pB J count M M0 cal poly far
  have q : 16≤v := Nat.le_trans (Nat.le_max_left ..) order
  have z : max lo₀ am₀≤v := Nat.le_trans (Nat.le_max_right ..) order
  have v0 : 0<v := by omega
  obtain ⟨cB,DB,nB,dB,MB,tB⟩ := poly
  have fit t (mem : t∈J) :=
    actual_tuple_read_credits_fit t v0 D n d M M0 (cal t mem)
      (xs v (Nat.le_trans (Nat.le_max_right ..) z) t.tags.length c D n d M (tB t mem) cB DB nB dB MB)
  have rel : ∀ {a b},hubIncidence (rosterHome H) a b→b∈rosterIncidence H a :=
    roster_incidence_coverage H
  have Uod : (allNativePorts v g).Nodup := addresses_nodup _ _
  have Uall (a : NativePort v g) : a∈allNativePorts v g := address_mem a
  exact choose (sampleScale v) (ts v (Nat.le_trans (Nat.le_max_left ..) z))
    B (rosterHome H) names (rosterIncidence H) D rel degree n d n0 s lo e s0 s1 l0 l1 e0 gain
    stock (allNativePorts v g) Uod p (fun a _ => pB a) J (sample_scale_test_count v J.length K q count)
    (M:Rat) Rat.natCast_nonneg v0 cal (fun t m => (fit t m).1) (fun t m => (fit t m).2.2)
    (fun t m => (fit t m).2.1) (fun _ _ _ _ _ u _ => Uall u.1) (fun _ _ _ _ _ _ _ a _ => Uall a)
    (fun t m T h ok => List.pairwise_map.mpr ((far t m T h ok).imp (fun {a b} z eq => by
      apply z
      change a.1=b.1 at eq
      rw [eq]
      exact pair_self _ _ _)))
    far

end BHPT.AtomPrep.PinMerge
