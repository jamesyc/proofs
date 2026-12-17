module
public import BHPT.SmallCoreOrdinaryAnchorDispatch
public import BHPT.SmallCorePhysicalOrdinaryInput

@[expose] public section

/-! All physical ordinary rows: empty extras and a completely fresh
frontier are deterministic, and the finite probability proof handles
both anchor scales above the common crude cutoff. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun Regular

/-- If the fresh-frontier exclusion applies for p³≤n, every other case
at this conservative host order meets the ordinary probability threshold.
Separate geometric bounds determine how large n must be relative to K. -/
theorem ordinary_density_dispatch (n p : Nat) (large : 10^48≤n) :
    p^3≤n ∨ 10^16≤p := by
  by_cases h : p^3≤n
  · exact .inl h
  · apply Or.inr
    apply Nat.le_of_not_gt
    intro small
    have b := Nat.pow_le_pow_left (Nat.le_of_lt small) 3
    have eq : (10^16:Nat)^3=10^48 := by decide +kernel
    rw [eq] at b
    exact h (Nat.le_trans b large)

namespace PhysicalOrdinaryInput
variable {F : Family g} {n spare I T e : Nat}
    {C : RawLedger F n spare (n/(2*I)) T (gap e)}
    {H : Graph w} (B : PhysicalOrdinaryInput C H)

/-- Each nonempty assigned physical row has the actual lower bound once
there are enough passive labels. Other ordinary guests get empty extras. -/
theorem large_or_extra (large : 100≤passive (totalEdges C.ordinary) n) (i : Fin C.ordinaryCount) :
    (C.row B.rows.rows i).length=0 ∨
      (passive (totalEdges C.ordinary) n)/3<(C.row B.rows.rows i).length := by
  unfold RawLedger.row
  split
  · exact .inr (B.rows.stock large _)
  · exact .inl rfl

end PhysicalOrdinaryInput

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

private theorem select_fresh_trace {H : Graph w} (R : List (Edge w)) (same : R.length=r)
    (rn : R.Nodup) (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (j : Nat) 
    (noMiss : ∀ y∈vertices R, miss y=[]) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  obtain ⟨tr,legal,_⟩ := run.exists_below (fun _ => 0) 1 (by rw [run.mean_const]; decide)
  refine ⟨tr,legal,fun A => ?_⟩
  refine S.from_fresh_frontier A.place R same rn matching available ?_
  intro x hx y hy
  apply Classical.byContradiction
  intro h
  have missx := (A.exactMiss y hy x (A.noOtherMiss x hx y hy h)).mp h
  exact List.not_mem_nil (noMiss y hy ▸ missx)

/-- Same original vertex IDs and physical endpoints in all cases.
Below the passive cutoff the caller masks the full blocked frontier
(or has an empty row); above it no abstract tail estimate is supplied. -/
theorem select_all_rows_from_exposure {H : Graph w} (p : Nat) (rp : r≤p)
    (large : 10^16≤p → r=0 ∨ p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β)
    (j : Nat) (cap : 10^16≤p → (2*K)*j≤p/25)

    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000) (K0 : 0<K)
    (freshSmall : p<10^16 → ∀ y∈vertices R,miss y=[]) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  by_cases big : 10^16≤p
  · rcases large big with empty | nonempty
    · have no : R=[] := List.eq_nil_of_length_eq_zero (same.trans empty)
      exact S.select_fresh_trace R same rn matching available forest miss run j (by simp [no,vertices])
    · exact S.select_anchor_dispatch p big rp nonempty R same rn matching available forest fn anchor low
        apart anchorOutside miss run floor floorPos enough β β0 j (cap big) hit top budget K0
  · exact S.select_fresh_trace R same rn matching available forest miss run j (freshSmall (Nat.lt_of_not_ge big))


theorem all_rows_from_exposure {H : Graph w} (p : Nat) (rp : r≤p)
    (large : 10^16≤p → r=0 ∨ p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β)
    (j : Nat) (cap : 10^16≤p → (2*K)*j≤p/25)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000) (K0 : 0<K)
    (freshSmall : p<10^16 → ∀ y∈vertices R,miss y=[]) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_all_rows_from_exposure p rp large R same rn matching available
    forest fn anchor low apart anchorOutside miss run floor floorPos enough β β0 j cap hit top budget K0 freshSmall) real

end OrdinarySlots
end BHPT.SmallCore
