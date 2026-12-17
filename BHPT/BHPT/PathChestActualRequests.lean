module
public import BHPT.PathChestInitialBalance

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {b j n g h l f m : Nat} {J : FProgram (hostOrder b) g n}
  {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {side : Fin (hostOrder b) → Bool}

/-- Active-only physical openings, parity at the old residual and the
two corrected diagonal totals. No assertion about later choices. -/
structure TrueRoom (J : FProgram (hostOrder b) g n) (L : SideLayout b)
    (G : Graph (hostOrder b)) (S : List (Fin j × Fin b))
    (side : Fin (hostOrder b) → Bool) (h l m : Nat) : Prop where
  sl : ∀ i, side (L.left.toFun i)=false
  sr : ∀ i, side (L.right.toFun i)=true
  active : ∀ e ∈ G.edges, e.low ≠ L.special ∧ e.high ≠ L.special
  noMate : ∀ x, L.arc (x,x) ∉ G.edges
  ends : ∀ i, (J.ends i).1≠L.special ∧ (J.ends i).2≠L.special
  wall : ∀ a, J.free a L.special = false
  quota : ∀ a, (jobsOf J a).length ≤ g
  lower : ∀ a, g ≤ 2*(jobsOf J a).length
  menus : ∀ a c (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 → L.special∉Y →
    4*(hostOrder b/h) ≤ (PathMenu.eligible G (J.staticGate side a c) (0:Fin 12) Y).length
  common : ∀ x y, x≠y → x≠L.special → y≠L.special → g ≤ l*(goodRows J x y).length
  parity : ∀ x,edgeIncidence x G.edges % 2 =
    (endIncidence x (L.pendingPairs S) + endIncidence x (requestsOf J)) % 2
  diag : ∀ z,edgeDiag side G.edges z + longDiag J side z = (S.length:Int)+3*n
  uniform : ∀ x, (FDiscrepancy side G (L.pendingPairs S) (requestsOf J) x).natAbs ≤ 4*m

theorem TrueRoom.estimate (r : TrueRoom J L G S side h l m)
    (stock : G.edges.length = 3*S.length + 11*n) :
    ForecastF J G side (L.pendingPairs S) L.special h l m := by
  refine ⟨r.quota,r.lower,?_,r.menus,r.common,?_,fun x => parity_start x (r.parity x),?_,?_⟩
  · intro i x hx
    rcases hx with p|p|p
    · rw [p];exact (r.ends i).1
    · rw [p];exact (r.ends i).2
    · intro e;subst x;exact Bool.noConfusion (p.symm.trans (r.wall _))
  · apply no_support side r.active _ r.ends
    intro a m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact ⟨L.left_active _,L.right_active _⟩
  · intro z
    apply initial_sides side z
    · intro a m
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      simp [r.sl,r.sr]
    · simpa only [SideLayout.pendingPairs,List.length_map] using stock
    · simpa only [SideLayout.pendingPairs,List.length_map] using r.diag
  · intro x;rw [initialRow_eq];exact r.uniform x

end BHPT.PathCase.StageG
