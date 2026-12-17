module
public import BHPT.SmallCoreExceptionalSpreadProgram

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

theorem thin_spread_source {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)
    (stock : 10*(AuxiliaryJ*p+(101*p+10000*A.U.length))≤n)
    (smallP : p≤20*A.U.length) :
    ∃ J : Z.SpreadOriginalJob A.M x hx,
      mass J.chosen (tipCount (Z.exceptionalFamily x))≤10001*A.U.length ∧
      ∀ u∈J.chosen,tipCount (Z.exceptionalFamily x) u≤A.U.length := by
  let T := Z.exceptionalFamily x
  let S := A.M.original x ((A.M.in_group x .spread).mp hx).1
  let pool := S.roster.filter (fun u => decide (AuxiliaryJ*tipCount T u<p))
  obtain ⟨small,rare⟩ := spread_case Z A.M hx
  obtain ⟨B,C,E,tail,eq,lo,hi,alo,ahi,clo,_,_,light⟩ :=
    S.spread_selected_prefix_sharp p AuxiliaryJ A.U.length small rare stock
  have em (u) (hu : u∈E) : tipCount T u≤A.U.length := by
    have h : u∈orderedForest T S.root pool := by
      rw [eq]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hu))
    have sm := of_decide_eq_true (List.mem_filter.mp ((orderedForest_perm T S.root _).mem_iff.mp h)).2
    change AuxiliaryJ*tipCount T u<p at sm
    unfold AuxiliaryJ at sm
    omega
  obtain ⟨Y,P,ey,yl,yh⟩ := crossing_prefix E (tipCount T) (10000*A.U.length) A.U.length clo em
  have upto : (B++C++Y).Sublist (orderedForest T S.root pool) := by
    rw [eq,ey]
    simpa only [List.append_assoc] using List.sublist_append_left (B++C++Y) (P++tail)
  have support (u : Fin T.order) (hm : u∈B++C++Y) : u∈S.roster :=
    (List.mem_filter.mp ((orderedForest_perm T S.root _).mem_iff.mp (upto.subset hm))).1
  have budget := Nat.le_trans (Nat.mul_le_mul_right (p/AuxiliaryJ)
    (by decide +kernel : 1000≤AuxiliaryJ)) (by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self p AuxiliaryJ)
  refine ⟨⟨B,C,Y,support,upto.nodup ((orderedForest_perm T S.root _).nodup_iff.mpr (S.distinct.filter _)),
    (orderedForest_ordered T S.root pool).sublist upto,⟨lo,?_⟩,⟨alo,ahi⟩,
    ⟨yl,?_⟩,light⟩,?_,fun u hu => em u (ey.symm ▸ List.mem_append_left P hu)⟩
  · change 1000*mass B (tipCount (Z.exceptionalFamily x))≤1001*p
    omega
  · exact Nat.le_trans yh (Nat.le_add_right _ _)
  · change mass Y (tipCount T)≤10001*A.U.length
    omega

structure ThinProgram (S : Z.NativeSpreadProgram A) : Prop where
  massCap : ∀ x (hx : x∈spreadLabels Z A),
    mass (S.source x hx).chosen (tipCount (Z.exceptionalFamily x))≤10001*A.U.length
  pile : ∀ x (hx : x∈spreadLabels Z A),∀ u∈(S.source x hx).chosen,
    tipCount (Z.exceptionalFamily x) u≤A.U.length

theorem thin_program (Rbig : 10^20≤R)
    (pSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) (n0 : 0<n)
    (active : p≤20*(spreadLabels Z A).length)
    (nonempty : spreadLabels Z A≠[]) : ∃ S : Z.NativeSpreadProgram A, ThinProgram Z A S := by
  obtain ⟨S⟩ := native_spread_program Z A Rbig pSmall n0 active nonempty
  have ⟨nd,_,_⟩ := active_geometry Z A.peel
  obtain ⟨stock,_⟩ := Z.native_auxiliary_budget_all A.peel.remain (List.nodup_append.mp nd).1 Rbig pSmall
  have smallP := Nat.le_trans active (Nat.mul_le_mul_left 20 (S.labelND.length_le_of_subset
    (label_sub Z A.M .spread)))
  let source (x : Fin (m+1+p)) (hx : x∈spreadLabels Z A) :=
    Classical.choose (thin_spread_source Z A hx stock smallP)
  refine ⟨⟨S.positive,S.large,S.labelND,source,?_,S.fresh⟩,
    fun _ hx => (Classical.choose_spec (thin_spread_source Z A hx stock smallP)).1,
    fun _ hx => (Classical.choose_spec (thin_spread_source Z A hx stock smallP)).2⟩
  intro x hx
  let J := source x hx
  have belongs := (A.M.original x ((A.M.in_group x .spread).mp hx).1).core
  exact Classical.choice (exact_spread_timeline _ _ _ _ J.distinct
    (fun _ h => belongs (J.support h)) J.order)

end BHPT.SmallCore.Regular.Layout
