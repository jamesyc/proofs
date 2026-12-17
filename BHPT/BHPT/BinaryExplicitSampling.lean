module
public import BHPT.BinaryNativeSampling
public import BHPT.AtomBulkFinishVote

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble

def nativeExposureCutoff (d ε : Rat) := max 2 (matchingSizeCut 8 ε (nativeWidthCap d))

theorem choose_native_exposure_at_cutoff (d ε : Rat) (d0 : 0<d) (d1 : d≤1) (ε0 : 0<ε) :
    ∀ v≥nativeExposureCutoff d ε,∀ {g : Nat} (R : Graph v) (Q : List (Request v g))
      (allow : Fin g×Fin v→Bool) (a : EdgeTag v→Fin g→Rat) (η : Rat)
      (L : NativeBinary R Q allow a d η) (η1 : η≤1),
      ∃ ω∈outcomes (allAddresses R g),∀ j : NativeExposureLabel R g,
        Box (j.test L d0 d1 η1 ω-
          expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
            (j.test L d0 d1 η1)) ε := by
  let M := 4/(d*d*d)
  have m0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  have m2 : 0≤38*M*M := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤38) m0) m0
  have A0 : 0≤nativeWidthCap d := by change _≤10+2*M+38*M*M; grind
  have he := initial_sample_at_cutoff 8 (nativeWidthCap d) ε A0 ε0
  intro v hv g R Q allow a η L η1
  have v2 : 2≤v := Nat.le_trans (Nat.le_max_left ..) hv
  let f j := NativeExposureLabel.test L d0 d1 η1 j
  let C j := Classical.choice (all_native_tests L d0 d1 η1 (by omega) j)
  obtain ⟨ω,hω,passing⟩ := he v (Nat.le_trans (Nat.le_max_right ..) hv) (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
    (nativeLabels R g) f (fun j => (C j).width) (allAddr_nd R g)
    (native_law_valid L d0 d1 η1) (native_label_budget R g L.guest_size v2)
    (fun j _ a ha => (C j).each a ha) (fun j _ => (C j).square)
  exact ⟨ω,hω,fun j => by
    obtain ⟨lo,hi⟩ := passing j (native_label_mem R g j)
    exact ⟨Rat.le_of_lt lo,Rat.le_of_lt hi⟩⟩

end BHPT.TerminalMoments
