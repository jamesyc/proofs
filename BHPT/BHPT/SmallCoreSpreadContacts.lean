module
public import BHPT.SmallCoreSpreadEntry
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

theorem cut_no_donor (e) (h : e∈((List.finRange d₀).flatMap (fun i => (B₂.cut.guest i).paid))) (y) (yw : y∈W) : ¬endpoint e y := by
  obtain ⟨⟨x,xm,xe⟩,⟨z,zm,ze⟩⟩ := (B₂.exactCut e).mp h
  have xu := label_sub Z A.M .spread ((Z.actual_spread_labels A x).mp xm).1
  have apart := (List.nodup_append.mp Z.exception_separate).2.2
  have xy := apart x (List.mem_append_left _ (A.peel.remain xu)) y yw
  have zy := apart z (List.mem_append_right _ zm) y yw
  have xz := (active_geometry Z A.peel).2.2 x xu
  have ne : x≠z := fun eq => xz (eq.symm ▸ zm)
  unfold endpoint at *
  grind

theorem lead_delta (x) (V : List (Fin N)) (hit : x∈W ∨ V=W) :
    (targetsInto (Z.internalDebits++B₂.after) V x).length =
      (targetsInto (Z.internalDebits++A.last) V x).length+
        (targetsInto core₀ V x).length := by
  have h : targetsInto ((List.finRange d₀).flatMap (fun i => (B₂.cut.guest i).paid)) V x=[] := by
    refine cross_targets_empty _ [x] _ x (by simp) ?_
    rintro e em ⟨⟨z,zm,ze⟩,⟨y,ym,ye⟩⟩
    have eq := List.mem_singleton.mp zm
    rcases hit with a|a
    · exact cut_no_donor Z A B S B₂ e em z (eq.symm ▸ a) ze
    exact cut_no_donor Z A B S B₂ e em y (a ▸ ym) ye
  rw [(targets_into_perm (B₂.pay.append_left _) V x).length_eq,←List.append_assoc,
    target_into_append,h,List.append_nil,←List.append_assoc,target_into_append,List.length_append]

theorem neighbors_u (x : Fin N) : targetsInto core₀ A.U x=targetsInto core₀ Q x := by
  unfold targetsInto
  apply List.filter_congr
  intro y ym
  apply decide_eq_decide.mpr
  refine ⟨?_,fun h => label_sub Z A.M .spread h⟩
  intro yu
  have h : y∈targetsInto core₀ A.U x := List.mem_filter.mpr ⟨ym,decide_eq_true yu⟩
  have covered (rows : List (Z.SpreadRow A S)) :
      y∈targetsInto (rows.flatMap (SpreadRow.paid Z A S)) A.U x → y∈Q := by
    induction rows with
    | nil => simp [targetsInto,debitTargets]
    | cons a l ih =>
      rw [List.flatMap_cons,target_into_append]
      intro t
      rcases List.mem_append.mp t with t|t
      · obtain ⟨⟨_,_,u,um,_,eq,_⟩,_⟩ := actual_debit_contact a.f (fun _ => true) t
        by_cases c : u∈bothSites Z A S a.i.property
        · exact eq ▸ a.center u c
        exact False.elim ((List.nodup_append.mp Z.exception_separate).2.2 y
          (List.mem_append_left _ (A.peel.remain yu)) _ (a.donor u um c) eq.symm)
      exact ih t
  exact covered (B₂.panel.ordered Z A S) h

include I in
theorem donor_contacts (x) (xw : x∈W) :
    (targetsInto (Z.internalDebits++B₂.after) W x).length≤Z.restLabels.length/8 ∧
    (targetsInto (Z.internalDebits++B₂.after) A.U x).length≤A.U.length/10000000000+1+2*qStop d₀ := by
  rw [lead_delta Z A B S B₂ x W (Or.inl xw),lead_delta Z A B S B₂ x A.U (Or.inl xw),
    neighbors_u Z A B S B₂ x]
  have a := I.init x xw
  have b := B₂.contact x xw
  have c := I.contact x xw
  have d := B₂.touch x xw
  have e := (I.envelope Z A B).2.2
  have f := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
  unfold qStop at *
  omega

include r in
theorem source_contacts (cols : HoldsColumns Z A S B₂) (x) (xq : x∈Q) :
    n*(targetsInto (Z.internalDebits++B₂.after) W x).length≤100*b₀*(101*p) := by
  rw [lead_delta Z A B S B₂ x W (Or.inr rfl),Z.native_spread_reverse_stock A xq r.real r.rates.active,
      List.length_nil,Nat.zero_add]
  have a := SpreadRow.cover Z A S r (B₂.panel.ordered Z A S)
  apply Nat.le_trans (a.qw x xq)
  apply Nat.mul_le_mul_left
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp xq
  have h := (cols j).2
  have l : (forestLoad ((B₂.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤
      101*(p:Rat) := Rat.le_trans h (by
        have pp : (0:Rat)≤(p:Rat) := by exact_mod_cast Nat.zero_le p
        grind)
  exact_mod_cast l

end SpreadStart
end BHPT.SmallCore.Regular.Layout
