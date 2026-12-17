module
public import BHPT.CoinOutcomes

@[expose] public section

namespace BHPT.Coins

def upperEvent (f : (α→Bool)→Rat) (c δ : Rat) (ω : α→Bool) : Rat :=
  indicator (decide (δ≤f ω-c))

end BHPT.Coins
