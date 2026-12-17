module
public import BHPT.SmallCoreExceptionalActualTape
public import BHPT.SmallCoreExceptionalSpreadPrefix

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {U : List (Fin (m+1+p))} (M : Z.ActualAux (U:=U))

theorem spread_case {x : Fin (m+1+p)} (h : x∈M.labelList .spread) :
    let S := M.original x ((M.in_group x .spread).mp h).1
    (∀ u∈S.roster,tipCount (Z.exceptionalFamily x) u<p) ∧
      (S.roster.filter (fun u => decide (p≤AuxiliaryJ*tipCount (Z.exceptionalFamily x) u))).length<AuxiliaryJ := by
  let hx := ((M.in_group x .spread).mp h).1
  have hxType := ((M.in_group x .spread).mp h).2
  rw [M.kind_at x hx] at hxType
  cases hcase : M.selection x hx with
  | single a b c => exact False.elim (AuxKind.noConfusion (hcase ▸ hxType))
  | cyclic a b c d e f => exact False.elim (AuxKind.noConfusion (hcase ▸ hxType))
  | spread small rare => exact ⟨small,rare⟩

structure SpreadOriginalJob (x : Fin (m+1+p)) (hx : x∈M.labelList .spread) where
  sample : List (Fin (Z.exceptionalFamily x).order)
  extra : List (Fin (Z.exceptionalFamily x).order)
  chosen : List (Fin (Z.exceptionalFamily x).order)
  support : (sample++extra++chosen)⊆(M.original x ((M.in_group x .spread).mp hx).1).roster
  distinct : (sample++extra++chosen).Nodup
  order : (sample++extra++chosen).Pairwise (fun u v =>
    (Z.exceptionalFamily x).graph.depth (M.original x ((M.in_group x .spread).mp hx).1).root u≤
    (Z.exceptionalFamily x).graph.depth (M.original x ((M.in_group x .spread).mp hx).1).root v)
  sampleWeight : p≤mass sample (tipCount (Z.exceptionalFamily x)) ∧
    1000*mass sample (tipCount (Z.exceptionalFamily x))≤1001*p
  auxWeight : 100*p≤mass (sample++extra) (tipCount (Z.exceptionalFamily x)) ∧
    mass (sample++extra) (tipCount (Z.exceptionalFamily x))≤100*p+p/AuxiliaryJ
  chosenWeight : 10000*U.length≤mass chosen (tipCount (Z.exceptionalFamily x)) ∧
    mass chosen (tipCount (Z.exceptionalFamily x))≤10000*U.length+U.length+Z.exceptionPassive.length
  eachAux : ∀ u∈sample++extra,AuxiliaryJ*tipCount (Z.exceptionalFamily x) u<p

theorem choose_spread_original {x : Fin (m+1+p)} (hx : x∈M.labelList .spread)
    (stock : 10*(AuxiliaryJ*p+(101*p+10000*U.length))≤n) :
    Nonempty (Z.SpreadOriginalJob M x hx) := by
  let T := Z.exceptionalFamily x
  let S := M.original x ((M.in_group x .spread).mp hx).1
  let pool := S.roster.filter (fun u => decide (AuxiliaryJ*tipCount T u<p))
  obtain ⟨small,rare⟩ := spread_case Z M hx
  obtain ⟨A,B,C,tail,eq,lo,hi,alo,ahi,clo,chi,nd,light⟩ :=
    S.spread_selected_prefix_sharp p AuxiliaryJ U.length small rare stock
  have ls : (A++B++C)++tail=orderedForest T S.root pool := by
    rw [eq]
    simp only [List.append_assoc]
  have upto : (A++B++C).Sublist (orderedForest T S.root pool) :=
    ls ▸ List.sublist_append_left _ _
  have support (u : Fin T.order) (hm : u∈A++B++C) : u∈S.roster :=
    (List.mem_filter.mp ((orderedForest_perm T S.root _).mem_iff.mp (upto.subset hm))).1
  have budget := Nat.le_trans (Nat.mul_le_mul_right (p/AuxiliaryJ)
    (by decide +kernel : 1000≤AuxiliaryJ)) (by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self p AuxiliaryJ)
  change mass A (tipCount T)≤p+p/AuxiliaryJ at hi
  have exactMass : 1000*mass A (tipCount T)≤1001*p := by omega
  refine ⟨⟨A,B,C,support,?_,(orderedForest_ordered T S.root pool).sublist upto,⟨lo,exactMass⟩,
    ⟨alo,ahi⟩,⟨clo,?_⟩,light⟩⟩
  · simpa only [List.append_assoc] using nd
  · omega

end BHPT.SmallCore.Regular.Layout
