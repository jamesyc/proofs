module
public import BHPT.SmallCoreSpecialLeafReplay
public import BHPT.SmallCoreGiantForestFront
public import BHPT.SmallCoreExceptionalSpreadResume

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native HighPivotPlacement
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable {cut : Nat} {pivot : (i : Fin g)→Option (Fin (F i).order)}
  {roots : (i : Fin g)→Fin (F i).order}
variable (Q : HighPivotPlacement F cut pivot roots Z.highDonor₀ Z.highDonor₁)
  (fallback : Fin (m+1+p))

/-- The installed giant row yields the true planted primary and all
original pending degree-one pivot leaves. Its nonpivot low forest
images in R are not confused with fringe secondary hosts. -/
noncomputable def giant_planted_primary (r : (i : Fin g)→Fin (F i).order)
    (i : Fin g) (spare : Nat) (giant : GiantPivot (F i) n spare (r i))
    (fit : (F i).size≤n) (small : 10*spare≤n)
    (is : pivot i=some (r i)) (bin : Q.bin i=activeHost p (slot F m i))
    (cut0 : 1≤cut)
    (row : Z.GiantForestRow C (seedLive F cut pivot) (lowGiantRoster (cut:=cut) pivot r)
      (Z.completeGiantSeed Q fallback) i) :
    PlantedPrimary (F:=F) (n:=n) (p:=p) (slot F m i) where
  owner := ⟨i,rfl,r i,giant_primary_stock (F i) n spare fit small giant⟩
  live := lowGiantRoster (cut:=cut) pivot r i++seedLive F cut pivot i
  placed := row.embedding.overComplete
  rootLive := List.mem_append_right _ ((mem_seed_live i (r i)).mpr (.inl is))
  rootAt := (row.stable _ ((mem_seed_live i (r i)).mpr (.inl is))).trans
    ((Q.seed_at_pivot fallback is).trans bin)
  tipsFree := by
    intro u up ul
    have full := giant_roster_exact (cut:=cut) pivot r i cut0 is
    have nd := full.nodup_iff.mpr (List.nodup_finRange _)
    exact (List.nodup_append.mp nd).2.2 u ul u up rfl

theorem giant_primary_fringe_occupied (r : (i : Fin g)→Fin (F i).order)
    (i : Fin g) (spare : Nat) (giant : GiantPivot (F i) n spare (r i))
    (fit : (F i).size≤n) (small : 10*spare≤n)
    (is : pivot i=some (r i)) (bin : Q.bin i=activeHost p (slot F m i))
    (cut0 : 1≤cut)
    (row : Z.GiantForestRow C (seedLive F cut pivot) (lowGiantRoster (cut:=cut) pivot r)
      (Z.completeGiantSeed Q fallback) i)
    (u : Fin (F i).order)
    (um : u∈(Z.giant_planted_primary C Q fallback r i spare giant fit small is bin cut0 row).live)
    (uf : row.embedding.image u∈Z.fringeLabels) :
    row.embedding.image u=activeHost p (slot F m i) ∨
      row.embedding.image u∈Q.pivotHighLabels (Q.bin i) := by
  rcases List.mem_append.mp um with a|a
  · obtain ⟨j,_,x,eq⟩ := Z.block_labels_mem.mp (row.regular u a)
    exact False.elim (Z.reg_addr_fringe j x (eq.symm ▸ uf))
  · rw [row.stable _ a]
    rcases (mem_seed_live i u).mp a with up|uh
    · exact .inl ((Q.seed_at_pivot fallback up).trans bin)
    · rw [show (Z.completeGiantSeed Q fallback i).image u=Q.seedImage fallback i u from rfl,
        Q.seed_at_high fallback uh]
      exact .inr (List.mem_map.mpr ⟨⟨⟨i,u⟩,uh⟩,List.mem_filter.mpr
        ⟨List.mem_attach _ _,decide_eq_true ⟨rfl,r i,is⟩⟩,rfl⟩)

end BHPT.SmallCore.Regular.Layout
