module
public import BHPT.SmallCoreSpreadForecast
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

structure SpreadStart (k : Nat) : Prop where
  scale : Scale n Paper.R Paper.δ
  ok : Accepted G n Paper.R (kept F m D)
  βlarge : Paper.farRate≤β
  passive : (p:Rat)≤BlockClass.theta Paper.R*(n:Rat)
  shape : p<8*A.U.length
  half : 2*(p+Z.roster.debris.length)≤k
  pay : k≤4*n
  sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k
  real : A.DonorStock Z
  init : A.DonorBound Z
  cap : ∀ y,forestLoad B.tips y≤tipStop n+k/2
  massCap : mass B.tips Prod.snd≤A.M.assisted.length*k
  contact : ∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++A.last) A.U y).length≤A.U.length/10000000000+1
  debts : LargeStock.AssistedDebt B.donors A.U.length p A.M.assisted.length

  forecast : DegreeForecast B.degrees Z.restLabels.length b₀ A.M.assisted.length

def HoldsColumns (S : Z.NativeSpreadProgram A) {tips : List (Fin N×Nat)}
    (O : Z.ActiveSpread A S k tips) : Prop :=
  ∀ j : Fin d₀,100*(p:Rat)-(p:Rat)/1000≤
    (forestLoad ((O.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat) ∧
    (forestLoad ((O.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000

namespace SpreadStart
variable (I : Z.SpreadStart A B k)
include I
theorem envelope : 100*10^100≤n ∧ 10^30*b₀≤n ∧
    10^108*(A.U.length+b₀)≤Z.restLabels.length := by
  have h := Paper.actual_width Z
  have ⟨wpos,w⟩ := Paper.actual_core_width I.scale
  have c := Z.actual_roster_length A.peel
  have bank : 10^108*(Z.roster.debris.length+width n Paper.R)≤Z.restLabels.length := by
    apply Z.actual_rest_rate
    have r : ((10^108:Nat):Rat)*BlockClass.theta Paper.R≤5*Paper.farRate/8 := by decide +kernel
    have beta := I.βlarge
    exact Rat.le_trans r (by grind)
  omega

theorem sized (S : Z.NativeSpreadProgram A) (active : p≤20*d₀) :
    Z.SpreadHyp A k := by
  have ⟨big,tiny,wide⟩ := I.envelope Z A B
  have sub := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
  refine ⟨I.scale,I.ok,fun x h => Nat.le_trans (I.sizes x
    (A.peel.remain (label_sub Z A.M .spread h))) I.pay,
    fun x h u _ => Z.actual_surviving_tip_half A.peel I.half x (label_sub Z A.M .spread h) u,
    ⟨S.large,active,by omega,by omega,big,I.pay,?_,S.labelND,
      (List.nodup_append.mp Z.exception_separate).2.1⟩,I.real,I.init⟩
  intro x xw h
  exact (List.nodup_append.mp Z.exception_separate).2.2 x
    (List.mem_append_left _ (A.peel.remain (label_sub Z A.M .spread h))) x xw rfl

theorem active_entry (active : p≤20*d₀) (ne : (Q)≠[]) :
    ∃ S : Z.NativeSpreadProgram A, ThinProgram Z A S ∧ Z.SpreadHyp A k ∧
      ∃ O : Z.ActiveSpread A S k B.tips, HoldsColumns Z A S O := by
  obtain ⟨S,thin⟩ := thin_program Z A (by decide +kernel) I.passive I.scale.npos active ne
  have r := I.sized Z A B S active
  have ⟨big,tiny,_⟩ := I.envelope Z A B
  have cnt := ActiveSpread.together Z A active
  have src := Z.actual_roster_length A.peel
  have bill : mass B.tips Prod.snd≤4*n*Z.roster.debris.length := by
    apply Nat.le_trans I.massCap
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul I.pay (by omega)
  have bank : mass B.tips Prod.snd+4*n*d₀≤tipStop n*(Z.restLabels.length/100) :=
    Paper.actual_spread_tip_budget Z I.βlarge I.scale big bill (by omega)
  exact ⟨S,thin,r,pay_active_spread_columns Z A S r _ bank I.cap tiny⟩

theorem dispatch :
    ((Q)⊆A.M.assisted ∧ Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits A.last) ∧
      (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++A.last)).edges) ∨
    ∃ S : Z.NativeSpreadProgram A, ThinProgram Z A S ∧ Z.SpreadHyp A k ∧
      ∃ O : Z.ActiveSpread A S k B.tips, HoldsColumns Z A S O := by
  by_cases e : (Q)=[]
  · exact Or.inl ⟨by rw [e];exact List.nil_subset _,⟨A.chronology⟩,A.selectedFresh⟩
  by_cases act : p≤20*d₀
  · exact Or.inr (I.active_entry Z A B act e)
  left
  refine ⟨?_,⟨A.chronology⟩,A.selectedFresh⟩
  unfold AuxMenu.assisted
  rw [ite_eq_left (Nat.lt_of_not_ge act)]
  exact List.subset_append_right _ _

variable (S : Z.NativeSpreadProgram A) (r : Z.SpreadHyp A k)
  (B₂ : Z.ActiveSpread A S k B.tips)

include r in
theorem before_degree :
    let degrees := B₂.forecast Z A S++B.degrees
    (∀ y,forestLoad degrees y≤Z.restLabels.length/8) ∧
    mass degrees Prod.snd≤2*b₀*(d₀+A.M.assisted.length) := by
  have wide := (I.envelope Z A B).2.2
  have d := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
  constructor
  · intro y
    have a := B₂.forecast_cap Z A S r y
    have b := I.forecast.load y
    change mass (_++_) _≤_
    rw [mass_append_exact]
    change forestLoad (B₂.forecast Z A S) y+forestLoad B.degrees y≤_
    unfold qStop at a
    omega
  rw [mass_append_exact,Nat.mul_add]
  refine Nat.add_le_add ?_ I.forecast.mass
  unfold ActiveSpread.forecast
  rw [mass_flat]
  have eq : 2*b₀*d₀=mass (List.finRange d₀) (fun _ => 2*b₀) := by
    rw [mass_const,List.length_finRange,Nat.mul_comm]
  rw [eq]
  apply DegreeLedger.sum_map_le
  intro i _
  rw [B₂.same_bill Z A S i]
  apply Nat.le_trans (prepay_core_mass (B₂.panel.f i) W
    ((full_live_perm Z A S (List.get_mem Q i)).nodup_iff.mpr (joined_nd Z A S (List.get_mem Q i)))
    (SpreadPanel.included Z A S i))
  exact Nat.mul_le_mul_left _ (Z.exceptional_profile I.scale I.ok A.peel.remain _
    (label_sub Z A.M .spread (List.get_mem Q i))).2.2.2

theorem before_tips :
    let tips := B₂.tipsDue Z A S++B.tips
    (∀ y,forestLoad tips y≤tipStop n+k/2) ∧
    mass tips Prod.snd≤k*(d₀+A.M.assisted.length) := by
  refine ⟨B₂.tip_cap Z A S,?_⟩
  rw [mass_append_exact,Nat.mul_add,Nat.mul_comm k A.M.assisted.length]
  refine Nat.add_le_add ?_ I.massCap
  unfold ActiveSpread.tipsDue
  rw [mass_flat]
  have eq : k*d₀=mass (List.finRange d₀) (fun _ => k) := by
    rw [mass_const,List.length_finRange,Nat.mul_comm]
  rw [eq]
  apply DegreeLedger.sum_map_le
  intro i _
  rw [B₂.same_bill Z A S i]
  have u := label_sub Z A.M .spread (List.get_mem Q i)
  have a := (Z.exceptional_profile I.scale I.ok A.peel.remain _ u).1
  exact Nat.le_trans (portion_mass (B₂.panel.f i)
    ((full_live_perm Z A S (List.get_mem Q i)).nodup_iff.mpr (joined_nd Z A S (List.get_mem Q i)))
    (SpreadPanel.included Z A S i) a) (I.sizes _ (A.peel.remain u))

end SpreadStart
end BHPT.SmallCore.Regular.Layout
