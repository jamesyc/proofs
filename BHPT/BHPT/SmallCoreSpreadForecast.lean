module
public import BHPT.SmallCoreActualLargeEntry
public import BHPT.SmallCoreSpreadBudget
public import BHPT.SmallCoreThinProgram
public import BHPT.SmallCoreSpreadFences
public import BHPT.SmallCoreNativeDonorCuts

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

local notation "Ix" => (Fin (List.length (spreadLabels Z A)))
local notation "G₁" => (fun i : Ix => Z.exceptionalFamily (List.get Q i))


namespace ActiveSpread
variable {tips : List (Fin (m+1+p)×Nat)} (B₂ : ActiveSpread Z A S k tips)

theorem clip_flat (rows : List (Z.SpreadRow A S)) :
    (SpreadRow.ledger Z A S rows).clip=rows.flatMap (fun a => (a.fees Z A S).clip) ∧
    (SpreadRow.ledger Z A S rows).tips=rows.flatMap (fun a => (a.fees Z A S).tips) := by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih => simp only [SpreadRow.ledger,Ledger.add,List.flatMap_cons,ih.1,ih.2,and_self]

noncomputable def forecast := (List.finRange d₀).flatMap (fun i =>
  prepay (B₂.cut.guest i).out W ((G₁) i).coreGraph.degree)
noncomputable def tipsDue := (List.finRange d₀).flatMap (fun i =>
  prepay (B₂.cut.guest i).out W (tipCount ((G₁) i)))

theorem tip_cap (y : Fin N) :
    forestLoad (B₂.tipsDue Z A S++tips) y≤tipStop n+k/2 := by
  have bills : B₂.tipsDue Z A S=(B₂.panel.bills Z A S).tips := by
    unfold SpreadPanel.bills SpreadPanel.ordered
    rw [(clip_flat Z A S _).2,List.flatMap_map]
    exact congrArg (List.flatMap · (List.finRange d₀)) (funext fun i =>
      B₂.same_bill Z A S i (tipCount ((G₁) i)))
  rw [bills]
  exact B₂.caps.tip y
private theorem bounded_rows {α : Type} {a b : Nat} (l : List α) (c e : α→Nat)
    (h : ∀ u,a*c u≤b*e u) : a*mass l c ≤ b*mass l e := by
  induction l with
  | nil => simp [mass]
  | cons u us ih =>
    change a*(c u+mass us c) ≤ b*(e u+mass us e)
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h u) ih


include r in
theorem forecast_cap (y : Fin N) :
    forestLoad (B₂.forecast Z A S) y≤2*(q₀+b₀) := by
  have L : q₀*forestLoad (B₂.forecast Z A S) y ≤
      (q₀+b₀)*forestLoad (B₂.panel.bills Z A S).clip y := by
    unfold SpreadPanel.bills SpreadPanel.ordered
    rw [(clip_flat Z A S _).1,List.flatMap_map]
    unfold forecast forestLoad
    rw [mass_flat,mass_flat]
    apply bounded_rows
    intro i
    rw [B₂.same_bill Z A S i]
    change q₀ * forestLoad (prepay (B₂.panel.f i) W ((G₁) i).coreGraph.degree) y ≤
      (q₀+b₀)*forestLoad (prepay (B₂.panel.f i) W (clipped ((G₁) i) d₀)) y
    simp only [forestLoad,prepay,mass,List.map_map,Function.comp_def]
    apply bounded_rows
    intro u
    split
    · have sz := (Z.exceptional_profile r.scale r.ok A.peel.remain _
        (label_sub Z A.M .spread (List.get_mem Q i))).2.2.2
      exact clipped_rescale (Nat.le_trans (List.length_filter_le ..) sz)
    simp
  have upper : forestLoad (B₂.panel.bills Z A S).clip y≤q₀+q₀ := by
    simpa only [Ledger.add,List.append_nil] using B₂.caps.clip y
  have active := r.rates.active
  have big := r.rates.positive
  have pos : 0<q₀ := by unfold qStop; omega
  apply Nat.le_of_mul_le_mul_left _ pos
  exact Nat.le_trans L (Nat.le_trans (Nat.mul_le_mul_left _ upper)
    (Nat.le_of_eq (by rw [←Nat.mul_two]; ac_rfl)))

include r in
theorem credits (thin : ThinProgram Z A S) (shape : p≤8*A.U.length)
    (npos : 0<n) (tiny : 10^20*b₀≤n) {B₀ : DonorMeters N}
    (h : LargeStock.AssistedDebt B₀ A.U.length p A.M.assisted.length) :
    let D₁ := (B₂.meters Z A S).append B₀
    let done := d₀+A.M.assisted.length
    done≤A.U.length ∧ D₁.Caps A.U.length p ∧
    10000000000*mass D₁.incidences Prod.snd≤A.U.length*done ∧
    mass D₁.selectedChildren Prod.snd≤10009*A.U.length*done ∧
    mass D₁.spreadChildren Prod.snd≤101*p*d₀ := by
  have nil (y) : forestLoad B₀.spreadChildren y=0 := by
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (DegreeLedger.sum_map_le _
      (fun a => if a.1=y then a.2 else 0) Prod.snd (fun _ _ => by split <;> omega)) (Nat.le_of_eq h.spread))
  refine ⟨together Z A r.rates.active,B₂.joint Z A S r B₀ h.incCap h.selCap nil,?_⟩
  simp only [DonorMeters.append,mass_append_exact,Nat.mul_add,h.spread,Nat.add_zero]
  obtain ⟨i,s,a⟩ := B₂.spread_totals Z A S thin shape npos tiny
  exact ⟨Nat.add_le_add i h.inc,Nat.add_le_add s h.selected,a⟩

end ActiveSpread
end BHPT.SmallCore.Regular.Layout
