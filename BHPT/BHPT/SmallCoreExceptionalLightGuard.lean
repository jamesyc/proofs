module
public import BHPT.SmallCoreExceptionalLightLoad

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster.NativeGuard
open Assisted DiffuseOwner ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {C : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))}
  {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
  {back : List (Edge (m+1+p))} {tariffs : GuardTariffs}
  {heads : Fin (m+1+p)→Nat} {slope : Nat}
  {degs tips : List (Fin (m+1+p)×Nat)}
  {i : Fin t} {I : List (Fin t)} {S : Z.LightWorld (t:=t)}
  {pairs : HeavyPairBook t (Fin (m+1+p))}

theorem advanceLight
    (H : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariffs heads slope degs tips
      (i::I) (S.carrier Z pairs))
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (size : Nat)
    {K : HeavyDatedJob.LightChoice Z (jobs Z A C i) S.history Q W [] (H.mask Z A size)}
    (B : K.Payment)
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariffs.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariffs.tipBump) :
    Nonempty (NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariffs heads slope degs tips I
      ((S.advance Z (jobs Z A C) i B).carrier Z pairs)) := by
  exact advanceOriginal Z A H fresh off size (S.postNative Z (jobs Z A C) pairs i B)
    (.refl _) degreeRoom tipRoom

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster.NativeGuard
