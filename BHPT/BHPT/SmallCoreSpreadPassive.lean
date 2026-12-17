module
public import BHPT.SmallCoreActualDispatchNumerics
public import BHPT.SmallCoreAssistedDatedBookJoin
public import BHPT.SmallCoreActualDispatch

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p R : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {w : Nat} {T : Tree} {H : Graph w} {live : List (Fin T.order)}

theorem prospective_slope (Y : Layout G F D n Paper.R Paper.δ β p qual)
    (sc : Scale n Paper.R Paper.δ) {a d : Nat}
    (cost : n*d≤100*coreBudget n Paper.R*a) : 10^200*d≤a := by
  have width := Nat.le_trans (Nat.mul_le_mul_left (10^220)
    (Nat.le_trans (Paper.actual_core_width sc).2 (Nat.le_add_left _ _))) (Paper.actual_width Y)
  apply Nat.le_of_mul_le_mul_left _ sc.npos
  calc
    n*(10^200*d) = 10^200*(n*d) := by ac_rfl
    _ ≤ 10^200*(100*coreBudget n Paper.R*a) := Nat.mul_le_mul_left _ cost
    _ = (10^200*100*coreBudget n Paper.R)*a := by ac_rfl
    _ ≤ n*a := Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.mul_le_mul_right _ (by decide +kernel)) width)

theorem prospective_load (f : PartialEmbedding T.graph H live) (L : List (Fin w))
    (x : Fin w) {s t : Nat} (cost : ∀u∈live, f.image u∈L→s*T.coreGraph.degree u≤t*tipCount T u) :
    s*forestLoad (prepay f L T.coreGraph.degree) x≤
    t*forestLoad (prepay f L (tipCount T)) x := by
  let V := live.filter (fun u => decide (f.image u∈L))
  change s*((V.map _).map _).sum≤t*((V.map _).map _).sum
  rw [List.map_map,List.map_map]
  change s*mass V _≤t*mass V _
  rw [←mass_scale,←mass_scale]
  apply DegreeLedger.sum_map_le
  intro u um
  simp only [Function.comp_def]
  split
  · exact cost u (List.mem_filter.mp um).1 (of_decide_eq_true (List.mem_filter.mp um).2)
  · simp
namespace LargeStock
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

variable {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    {B : Z.LargeStock M done jobs}
    {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}
    (H₀ : Run Z M B last)
local notation "J" => (DatedJob Z (A:=A) (b:=b) (K:=K) (q:=q) (z:=z) Q W)

theorem Run.passive_sites (a : J) (am : a∈H₀.dates) :
    ((finalLive a.job.source.fixed a.job.source.steps).filter
      (fun u => decide (a.receipt.core.image u∈Q))).Perm
      (a.job.source.main.g₀::a.job.source.main.g₁::a.job.source.main.centers) := by
  induction H₀ with
  | finish => simp [Run.dates] at am
  | @add done j rest v pay next _ _ _ _ tail ih =>
    rcases List.mem_cons.mp am with rfl|mem
    · have id : j.id∈C := v.stepCount ▸ List.mem_append_right done
        (show j.id∈(j::rest).map LargeGuest.id from List.mem_cons_self)
      exact j.source.source_on_panel pay.core
        (pay.outside.symm ▸ M.sep _ id)
        (pay.guardPlaced.1.symm ▸ v.pairIn List.mem_cons_self)
        (pay.guardPlaced.2.symm ▸ v.pairIn (List.mem_cons_of_mem _ List.mem_cons_self))
        pay.centerPlaced pay.donorPlaced (fun y yw yq => M.outsideW _ yw (List.mem_append_left _ yq))
    · exact ih mem

theorem Run.passive_perm :
    (H₀.dates.flatMap (fun a => prepay a.receipt.core Q (tipCount (A a.job.id)))).Perm
    (H₀.dates.flatMap (fun a => a.job.source.weightBill a.receipt.core)) := by
  suffices ∀ (L : List J), L⊆H₀.dates →
      (L.flatMap (fun a => prepay a.receipt.core Q (tipCount (A a.job.id)))).Perm
      (L.flatMap (fun a => a.job.source.weightBill a.receipt.core)) from this _ (fun _ h => h)
  intro L
  induction L with
  | nil => exact fun _ => .nil
  | cons a L ih =>
    intro sub
    exact List.Perm.append ((H₀.passive_sites Z M a (sub List.mem_cons_self)).map
      (fun u => (a.receipt.core.image u,tipCount (A a.job.id) u)))
      (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))

include H₀ in
theorem Run.passive_forecast (x : Fin (m+1+p)) :
    n*forestLoad (H₀.dates.flatMap
      (fun a => prepay a.receipt.core Q (A a.job.id).coreGraph.degree)) x≤
      100*b*((10^10+1)*p) := by
  have entries := H₀.weight_book_from_dates Z M
  have bound := last.peakBook x
  rw [entries,forestLoad,mass_append_exact,mass_append_exact] at bound
  have cap : forestLoad (H₀.dates.flatMap (fun a => prepay a.receipt.core Q (tipCount (A a.job.id)))) x≤
      (10^10+1)*p := by
    unfold forestLoad mass
    rw [((H₀.passive_perm Z M).map _).sum_nat]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) bound)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left (100*b) cap)
  generalize eq : H₀.dates = L
  have sub : L⊆H₀.dates := eq ▸ (fun _ h => h)
  clear eq
  induction L with
  | nil => simp [forestLoad,mass]
  | cons a L ih =>
    have cost := prospective_load a.receipt.core Q x (s:=n) (t:=100*b)
      (fun u hu uq => (a.job.source.main.threshold u ((H₀.passive_sites Z M a (sub List.mem_cons_self)).mem_iff.mp
        (List.mem_filter.mpr ⟨hu,decide_eq_true uq⟩))).2.2)
    simp only [List.flatMap_cons,forestLoad,mass_append_exact,Nat.mul_add]
    exact Nat.add_le_add cost (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
end LargeStock

theorem passive_price (Y : Layout G F D n Paper.R Paper.δ β p qual)
    (sc : Scale n Paper.R Paper.δ) {a d : Nat}
    (shape : p<8*d)
    (cost : n*a≤100*coreBudget n Paper.R*((10^10+1)*p)) : 10^100*a≤d := by
  have h := prospective_slope Y sc cost
  omega

end BHPT.SmallCore.Regular.Layout
