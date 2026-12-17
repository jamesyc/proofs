module
public import BHPT.SmallCoreRegularRates

@[expose] public section

/-! VL constants only. This does not yet set ε for later forest placement. -/
namespace BHPT.SmallCore.Regular.Paper

def R := (10:Nat)^1000
def κ := (10:Nat)^100
def δ := gap ((10:Nat)^140)
def farRate := gap ((10:Nat)^200)
def nearRate := gap ((10:Nat)^60)
def allowance := gap ((10:Nat)^210)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem rates {ε : Rat} (u : ε≤allowance) :
    Rates R κ δ farRate nearRate ε := by
  have sparse : 2*ε+BlockClass.precision R+BlockClass.theta R≤farRate := by
    have h : 2*allowance+BlockClass.precision R+BlockClass.theta R≤farRate :=
      by decide +kernel
    grind
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,sparse,by decide +kernel,
    by decide +kernel⟩

end BHPT.SmallCore.Regular.Paper
