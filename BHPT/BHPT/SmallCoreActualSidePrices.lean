module
public import BHPT.SmallCoreActualDispatchNumerics

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual)

theorem actual_roster_length {C : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C E) :
    C.length≤Z.roster.debris.length := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1
  have cnd := nd.sublist S.remain_sublist_native
  simpa only [exceptionActive,List.length_map] using cnd.length_le_of_subset S.remain

/-- Mixed §4: all dated contributions fit within a single non-donor
invoice. Each component is measured on its already selected tickets. -/
theorem actual_side_prices {C : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C E)
    {k a b c : Nat} (nk : n≤k) (large : p<8*C.length)
    (selected : a≤10300*C.length) (spread : b≤200*p)
    (aux : c≤(9+9*10^30)*C.length) :
    a+b+c≤k := by
  have cnt := Z.actual_roster_length S
  have mBig : 10^220*C.length≤n :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans cnt (Nat.le_add_right _ (width n Paper.R)))) (Paper.actual_width Z)
  have q : (10300+1600+9+9*10^30)*C.length≤10^220*C.length :=
    Nat.mul_le_mul_right _ (by decide +kernel)
  simp only [Nat.add_mul] at q
  omega

/-- Individual surviving original tip piles obey the half-size
condition, independent of where their original core vertices were placed. -/
theorem actual_surviving_tip_half {C : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C E) {k : Nat}
    (panel : 2*(p+Z.roster.debris.length)≤k) :
    ∀ x∈C,∀ u : Fin (Z.exceptionalFamily x).order,tipCount (Z.exceptionalFamily x) u≤k/2 := by
  intro x hx u
  have h := S.closed x hx u
  have cnt := Z.actual_roster_length S
  have l : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  have bill : tipCount (Z.exceptionalFamily x) u<C.length+p := by simpa only [l] using h
  omega

include Z in
theorem actual_passive_panel_price {k : Nat}
    (ps : (p:Rat)≤BlockClass.theta Paper.R*(n:Rat)) (nk : n≤k) :
    (10^10+1)*p≤k := by
  simpa only [panelOrder,List.append_nil,show Z.exceptionPassive.length=p by simp [exceptionPassive]]
    using (Paper.actual_small_panel Z (C:=[]) (by simp) (by simp) ps nk)

/-- Bills represented by three disjoint lists may be charged from the
exact append, without replacing source tickets by the cardinal bound. -/
theorem actual_side_receipts {C : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C E)
    {k : Nat} {α : Type} (selected spread aux : List α) (fare : α→Nat)
    (nk : n≤k) (large : p<8*C.length)
    (hs : mass selected fare≤10300*C.length) (hp : mass spread fare≤200*p)
    (ha : mass aux fare≤(9+9*10^30)*C.length) :
    mass (selected++spread++aux) fare≤k := by
  simp only [mass,List.map_append,List.sum_append] at *
  exact Z.actual_side_prices S nk large hs hp ha

end BHPT.SmallCore.Regular.Layout
