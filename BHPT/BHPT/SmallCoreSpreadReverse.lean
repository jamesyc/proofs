module
public import BHPT.SmallCoreSpreadNativeEntry

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p R : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
namespace LargeStock
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

theorem Run.outside_cost {done : List (Fin (m+1+p))}
    {jobs : List (LargeGuest A p K n b q z)}
    {B : Z.LargeStock M done jobs}
    {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}
    (H : Run Z M B last) (x : Fin (m+1+p)) (xc : x∈C) :
    n*(targetsInto H.placedCore W x).length≤if x∈jobs.map LargeGuest.id then 100*b*p else 0 := by
  induction H with
  | finish => simp [Run.placedCore,targetsInto,debitTargets]
  | @add done j rest v pay next _ _ _ _ tail ih =>
    have restND := (List.nodup_append.mp (v.stepCount.symm ▸ v.Cnd :
      (done++(j::rest).map LargeGuest.id).Nodup)).2.1
    have absent := (List.nodup_cons.mp restND).1
    rw [Run.placedCore,target_into_append,List.length_append,Nat.mul_add,List.map_cons]
    by_cases eq : x=j.id
    · subst x
      rw [ite_eq_left List.mem_cons_self]
      rw [ite_eq_right absent] at ih
      have up : (targetsInto (pay.core.payment (fun _ => true)) W j.id).length≤
          (A j.id).coreGraph.degree j.source.outside := Nat.le_trans (List.length_filter_le ..)
        (Nat.le_trans (pay.core.payment_debit_charge _ (j.source.core_bundle_live _ List.mem_cons_self)
          pay.outside) (j.source.prefix_degree_le _))
      have h := Nat.le_trans (Nat.mul_le_mul_left n up)
        (Nat.le_trans (j.eligible.bounds _ (j.source.source List.mem_cons_self)).2.2
          (Nat.mul_le_mul_left _ (Nat.le_of_lt j.source.outsideStock.2)))
      omega
    · have g0 : pay.core.image j.source.main.g₀∈Q :=
        pay.guardPlaced.1.symm ▸ v.pairIn List.mem_cons_self
      have g1 : pay.core.image j.source.main.g₁∈Q :=
        pay.guardPlaced.2.symm ▸ v.pairIn (List.mem_cons_of_mem _ List.mem_cons_self)
      have off := j.source.foreign_outside_untouched pay.core j.id x pay.outside eq xc
        M.sep M.outsideW g0 g1 pay.centerPlaced pay.donorPlaced
      simp only [targetsInto,off,List.filter_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,
        List.mem_cons,eq,false_or]
      exact ih
end LargeStock

variable (A : Z.NativeAuxTape) (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)
local notation "V" => Z.restLabels
local notation "P" => Z.exceptionPassive
local notation "N" => (m+1+p)
local notation "J" => Z.exceptionalLabels

theorem off_rest (e : Edge N) (inside : onPanel J e) (y) (yw : y∈V) : ¬endpoint e y := by
  intro hit
  have inJ : y∈J := hit.elim (fun eq => eq ▸ inside.1) (fun eq => eq ▸ inside.2)
  exact (List.nodup_append.mp Z.exception_separate).2.2 _ inJ _ yw rfl

theorem no_rest_targets (E : List (Edge N)) (x : Fin N) (inside : ∀ e∈E,onPanel J e) :
    targetsInto E V x=[] := by
  apply cross_targets_empty E [x] V x (by simp)
  rintro e em ⟨_,⟨y,yw,ye⟩⟩
  exact off_rest Z e (inside e em) y yw ye

theorem peel_core_clear (x : Fin N) (xu : x∈A.U) :
    targetsInto (Z.internalDebits++A.peelPaid) V x=[] := by
  have xo : x∈J := List.mem_append_left _ (A.peel.remain xu)
  have none : targetsInto Z.internalDebits V x=[] := by
    apply cross_targets_empty Z.internalDebits [x] V x (by simp)
    rintro e em ⟨⟨a,am,ae⟩,_⟩
    have key : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
      rw [Orientation.name,ite_eq_left (show e.low.val≤e.high.val from Nat.le_of_lt e.property)]
      exact List.mem_map.mpr ⟨e,em,rfl⟩
    have ax := List.mem_singleton.mp am
    rcases ae with h|h
    · exact Z.exceptional_no_internal ((ax.symm.trans h) ▸ xo)
        (Z.hit_internal_name (Orientation.name_swap (e.high,e.low) ▸ key))
    exact Z.exceptional_no_internal ((ax.symm.trans h) ▸ xo) (Z.hit_internal_name key)
  rw [target_into_append,none,List.nil_append]
  apply no_rest_targets
  intro e em
  have a := (A.peel.debit_spec (List.nodup_append.mp Z.exception_separate).1 e).mp em
  exact ⟨a.1,a.2.1⟩

theorem initial_rest_contacts (x : Fin N) :
    (targetsInto (Z.internalDebits++A.last) V x).length =
      (targetsInto (Z.internalDebits++A.pre.payment) V x).length := by
  have sub (k : AuxKind) : A.M.labelList k⊆A.U := label_sub Z A.M k
  have sep (k : AuxKind) : ∀ y∈A.M.labelList k,y∉P :=
    fun y h => (active_geometry Z A.peel).2.2 y (sub k h)
  have off (k : AuxKind) (E : List (Edge N)) (bill : ∀ e∈E,crossHits (A.M.labelList k) P e) :
      targetsInto E V x=[] := by
    apply no_rest_targets
    intro e em
    have a := cross_on_panel (sep k) (bill e em)
    have cut : A.M.labelList k++P⊆J := fun _ hm =>
      (List.mem_append.mp hm).elim (fun h => List.mem_append_left _ (A.peel.remain (sub k h)))
        (List.mem_append_right _)
    exact ⟨cut a.1,cut a.2⟩
  have s := off .single A.singlesPaid (fun e h =>
    (Z.single_payment_exact A.M A.singles (sep .single) e).mp h)
  have eq := (targets_into_perm (A.afterSingle.append_left Z.internalDebits) V x).length_eq
  conv at eq => rhs; rw [←List.append_assoc,target_into_append,s,List.append_nil]
  rcases A.cyclic with ⟨_,h⟩|⟨C,h⟩
  · rw [h];exact eq
  have v := off .cyclic _ (fun e h => (C.exact_cut Z A.M e).mp h)
  rw [←h,(targets_into_perm (C.billing.append_left _) V x).length_eq,←List.append_assoc,
    target_into_append,v,List.append_nil]
  exact eq

include B in
theorem assisted_rest_contacts (free : A.DonorStock Z) (x : Fin N) (xu : x∈A.U) :
    n*(targetsInto (Z.internalDebits++A.last) V x).length ≤ 100*coreBudget n R*p := by
  have xw : x∉V := fun h => (List.nodup_append.mp Z.exception_separate).2.2 _
    (List.mem_append_left _ (A.peel.remain xu)) _ h rfl
  by_cases inside : x∈A.M.assisted
  case neg =>
    have miss : targetsInto (Z.internalDebits++A.last) V x=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y ym
      obtain ⟨hit,yw⟩ := List.mem_filter.mp ym
      obtain ⟨e,hm,xy⟩ := List.mem_map.mp hit
      obtain ⟨m₁,xh⟩ := List.mem_filter.mp hm
      have off : x∉P++A.M.assisted++V := by
        simp only [List.mem_append]
        exact fun h => h.elim (fun h => h.elim ((active_geometry Z A.peel).2.2 _ xu) inside) xw
      have a := free e x xu off (of_decide_eq_true xh : x=e.low ∨ x=e.high) ⟨y,of_decide_eq_true yw,xy ▸ other_is_endpoint x e⟩
      exact (mem_debitForest.mp a).2 m₁
    rw [miss,List.length_nil,Nat.mul_zero]
    exact Nat.zero_le _
  rw [initial_rest_contacts Z A]
  rcases B.fromRun with ⟨_,_,f,_⟩|⟨Y,_,_,_,_,_,_,f⟩
  · rw [(targets_into_perm (f.append_left _) V x).length_eq,peel_core_clear Z A x xu]
    exact Nat.zero_le _
  have skip : targetsInto Y.last.cut.physical.paid V x=[] := by
    apply no_rest_targets
    intro e em
    have a := clique_iff_onPanel.mp (mem_debitForest.mp (Y.last.cut.physical.physical em)).1
    have sub : P++A.M.assisted⊆J := fun _ h => (List.mem_append.mp h).elim
      (List.mem_append_right _) (fun h => List.mem_append_left _ (A.peel.remain (A.M.assisted_inside h)))
    exact ⟨sub a.1,sub a.2⟩
  rw [(targets_into_perm (f.append_left _) V x).length_eq,←List.append_assoc,target_into_append,
    peel_core_clear Z A x xu,List.nil_append,target_into_append,skip,List.append_nil]
  · have cost := Y.executed.outside_cost Z Y.rates x inside
    rw [Y.ids,ite_eq_left inside] at cost
    exact cost

end BHPT.SmallCore.Regular.Layout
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

theorem off_delta (x) (xu : x∈A.U) (notQ : x∉Q) :
    targetsInto core₀ W x=[] := by
  have xw : x∉W := fun h => (List.nodup_append.mp Z.exception_separate).2.2 _
    (List.mem_append_left _ (A.peel.remain xu)) _ h rfl
  have clear (rows : List (Z.SpreadRow A S)) :
      targetsInto (rows.flatMap (SpreadRow.paid Z A S)) W x=[] := by
    induction rows with
    | nil => simp [targetsInto,debitTargets]
    | cons a rows ih =>
      rw [List.flatMap_cons,target_into_append,ih,List.append_nil]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y h
      obtain ⟨⟨u,um,_,_,eq,_,_⟩,_⟩ := actual_debit_contact a.f (fun _ => true) h
      by_cases c : u∈bothSites Z A S a.i.property
      · exact notQ (eq ▸ a.center u c)
      exact xw (eq ▸ a.donor u um c)
  exact clear _

theorem reverse_rate (sc : Scale n Paper.R Paper.δ) (shape : p<8*A.U.length) {a : Nat}
    (bound : n*a≤100*b₀*(101*p)) : 10^100*a≤A.U.length := by
  have small := (Paper.actual_core_width sc).2
  have ratio : 10^220*b₀≤n := Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans small (Nat.le_add_left _ _))) (Paper.actual_width Z)
  apply (Nat.mul_le_mul_left_iff sc.npos).mp
  calc
    n*(10^100*a) = 10^100*(n*a) := by ac_rfl
    _ ≤ 10^100*(100*b₀*(101*p)) := Nat.mul_le_mul_left _ bound
    _ ≤ 10^100*(100*b₀*(101*(8*A.U.length))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt shape)))
    _ = (10^100*100*101*8*b₀)*A.U.length := by ac_rfl
    _ ≤ n*A.U.length := Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.mul_le_mul_right _ (by decide +kernel)) ratio)

include I in
theorem unspread_to_donor (x) (xu : x∈A.U) :
    10^100*(targetsInto (Z.internalDebits++A.last) W x).length≤A.U.length := by
  have a := assisted_rest_contacts Z A B I.real x xu
  exact reverse_rate Z A I.scale I.shape (Nat.le_trans a (Nat.mul_le_mul_left _ (by omega)))

include I r in
theorem after_to_donor (cols : HoldsColumns Z A S B₂) (x) (xu : x∈A.U) :
    10^100*(targetsInto (Z.internalDebits++B₂.after) W x).length≤A.U.length := by
  by_cases h : x∈Q
  · exact reverse_rate Z A I.scale I.shape (source_contacts Z A B S r B₂ cols x h)
  rw [lead_delta Z A B S B₂ x W (Or.inr rfl),off_delta Z A B S B₂ x xu h,List.length_nil,Nat.add_zero]
  exact unspread_to_donor Z A B I x xu

end SpreadStart
end BHPT.SmallCore.Regular.Layout
