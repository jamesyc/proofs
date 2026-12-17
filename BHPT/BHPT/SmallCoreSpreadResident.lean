module
public import BHPT.SmallCoreSpreadPassive
public import BHPT.SmallCoreSpreadReverse
public import BHPT.SmallCoreActualSpreadBudget

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual)
  (A : Z.NativeAuxTape) (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)
  {k : Nat}
local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n Paper.R)
local notation "d₀" => (List.length (spreadLabels Z A))

namespace SpreadStart
variable (I : Z.SpreadStart A B k)
  (S : Z.NativeSpreadProgram A) (r : Z.SpreadHyp A k)
  (B₂ : Z.ActiveSpread A S k B.tips)
local notation "P" => Z.exceptionPassive
local notation "core₀" => (B₂.panel.coreDelta Z A S)

theorem spread_receipt (a : Z.SpreadRow A S) :
    (prepay a.f A.U (tipCount (Z.exceptionalFamily a.i.val))).Perm (a.invoice Z A S) := by
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (((full_live_perm Z A S a.i.property).nodup_iff.mpr (joined_nd Z A S a.i.property)).filter _)
    ((both_sites_perm Z A S a.i.property).nodup_iff.mpr
      (List.nodup_append.mp (S.source _ a.i.property).distinct).1)).mpr
  intro u
  rw [List.mem_filter]
  constructor
  · rintro ⟨um,uq⟩
    apply Classical.byContradiction
    intro ne
    have xu := of_decide_eq_true uq
    exact (List.nodup_append.mp Z.exception_separate).2.2 _
      (List.mem_append_left _ (A.peel.remain xu)) _ (a.donor u um ne) rfl
  intro um
  refine ⟨?_,decide_eq_true (label_sub Z A.M .spread (a.center _ um))⟩
  apply (full_live_perm Z A S a.i.property).mem_iff.mpr
  rcases List.mem_append.mp um with h|h
  · exact List.mem_append_left _ (List.mem_filter.mp h).1
  exact List.mem_append_right _ (List.mem_filter.mp h).1

theorem spread_weight (cols : HoldsColumns Z A S B₂) (x : Fin N) :
    forestLoad ((List.finRange d₀).flatMap (fun i =>
      prepay (B₂.panel.f i) A.U (tipCount (Z.exceptionalFamily ((Q).get i))))) x≤101*p := by
  have perm (rows : List (Z.SpreadRow A S)) :
      (rows.flatMap (fun a => prepay a.f A.U (tipCount (Z.exceptionalFamily a.i.val)))).Perm
      (rows.flatMap (SpreadRow.invoice Z A S)) := by
    induction rows with
    | nil => exact .nil
    | cons a rows ih => exact (spread_receipt Z A S a).append ih
  have id := perm (B₂.panel.ordered Z A S)
  unfold SpreadPanel.ordered at id
  rw [List.flatMap_map] at id
  refine Nat.le_trans (Nat.le_of_eq ((id.map (fun e : Fin N×Nat => if e.1=x then e.2 else 0)).sum_nat)) ?_
  change forestLoad ((B₂.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) x≤101*p
  by_cases xq : x∈Q
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp xq
    have h := (cols j).2
    have l : (forestLoad ((B₂.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤
        101*(p:Rat) := Rat.le_trans h (by
          have pp : (0:Rat)≤(p:Rat) := by exact_mod_cast Nat.zero_le p
          grind)
    exact_mod_cast l
  have zero (l : List (Fin N×Nat)) (off : ∀a∈l,a.1∈Q) : forestLoad l x=0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ne : a.1≠x := fun e => xq (e ▸ off _ List.mem_cons_self)
      simp only [forestLoad,mass,List.map_cons,List.sum_cons,ite_eq_right ne,Nat.zero_add]
      exact ih (fun _ h => off _ (List.mem_cons_of_mem _ h))
  apply Nat.le_trans (Nat.le_of_eq (zero _ ?_)) (Nat.zero_le _)
  intro e em
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp em
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp h
  exact a.center u um

end SpreadStart
end BHPT.SmallCore.Regular.Layout
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p R : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
namespace LargeStock
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

variable {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    {B : Z.LargeStock M done jobs}
    {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}
    (H₀ : Run Z M B last)
local notation "J" => (DatedJob Z (A:=A) (b:=b) (K:=K) (q:=q) (z:=z) Q W)


theorem Run.survivor_weight (U : List (Fin (m+1+p))) (x : Fin (m+1+p))
    (sub : C⊆U) (apart : ∀y∈U,y∉Q) (don : ∀y∈U,y∉W) :
    forestLoad (H₀.dates.flatMap (fun a => prepay a.receipt.core U (tipCount (A a.job.id)))) x≤
      if x∈jobs.map LargeGuest.id then p else 0 := by
  induction H₀ with
  | finish => simp [Run.dates,forestLoad,mass]
  | @add done j rest v pay next _ _ _ _ tail ih =>
    have id : j.id∈C := v.stepCount ▸ List.mem_append_right done
        (show j.id∈(j::rest).map LargeGuest.id from List.mem_cons_self)
    have a : pay.core.image j.source.main.g₀∈Q := pay.guardPlaced.1.symm ▸ v.pairIn List.mem_cons_self
    have c : pay.core.image j.source.main.g₁∈Q := pay.guardPlaced.2.symm ▸ v.pairIn (List.mem_cons_of_mem _ List.mem_cons_self)
    have one : ((finalLive j.source.fixed j.source.steps).filter
        (fun u => decide (pay.core.image u∈U))).Perm [j.source.outside] := by
      apply (List.perm_ext_iff_of_nodup (j.source.prefix_live_distinct.filter _) (by simp)).mpr
      intro u
      rw [List.mem_filter,List.mem_singleton]
      constructor
      · rintro ⟨um,uu⟩
        have yu := of_decide_eq_true uu
        rcases j.source.main_or_donor u um with main|donor
        · change u∈j.source.outside::j.source.main.g₀::j.source.main.g₁::j.source.main.centers at main
          rcases List.mem_cons.mp main with rfl|l
          · rfl
          rcases List.mem_cons.mp l with rfl|l
          · exact False.elim (apart _ yu a)
          rcases List.mem_cons.mp l with rfl|h
          · exact False.elim (apart _ yu c)
          exact False.elim (apart _ yu (pay.centerPlaced u h))
        exact False.elim (don _ yu (pay.donorPlaced _ donor))
      · rintro rfl
        exact ⟨j.source.core_bundle_live _ List.mem_cons_self,decide_eq_true (pay.outside.symm ▸ sub id)⟩
    have exactPrice : prepay pay.core U (tipCount (A j.id)) =
        [(j.id,tipCount (A j.id) j.source.outside)] := by
      rw [prepay,List.perm_singleton.mp one,List.map_cons,List.map_nil,pay.outside]
    rw [Run.dates,List.flatMap_cons]
    change forestLoad (prepay pay.core U (tipCount (A j.id)) ++ _) x ≤ _
    rw [exactPrice,forestLoad,mass_append_exact,List.map_cons]
    have restND := (List.nodup_append.mp (v.stepCount.symm ▸ v.Cnd :
      (done++(j::rest).map LargeGuest.id).Nodup)).2.1
    by_cases e : x=j.id
    · subst x
      rw [ite_eq_right (List.nodup_cons.mp restND).1] at ih
      simp only [List.mem_cons_self,ite_true,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt j.source.outsideStock.2) ih) (Nat.le_refl _)
    · simp only [List.mem_cons,e,false_or]
      simpa only [forestLoad,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_eq_right (Ne.symm e),
        Nat.zero_add] using ih
end LargeStock
end BHPT.SmallCore.Regular.Layout
