module
public import BHPT.SmallCoreExceptionalDonorOriginal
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

theorem same_bill (i : Ix) (c : Fin ((G₁) i).order→Nat) :
    prepay (B₂.cut.guest i).out W c = prepay (B₂.panel.f i) W c := by
  unfold prepay
  rw [List.filter_append]
  have no : ((List.finRange p).map (B₂.cut.guest i).leaf).filter
      (fun u => decide ((B₂.cut.guest i).out.image u∈W))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro u h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [(B₂.cut.guest i).assigned]
    simp [SpreadPanel.paidHead_out Z j]
  rw [no,List.append_nil]
  have eq : (liveIDs Z A S i).filter (fun u => decide ((B₂.cut.guest i).out.image u∈W)) =
      (liveIDs Z A S i).filter (fun u => decide ((B₂.panel.f i).image u∈W)) :=
    List.filter_congr (fun u h => by rw [(B₂.cut.guest i).extendsOld u h])
  rw [eq]
  apply List.map_congr_left
  intro u h
  rw [(B₂.cut.guest i).extendsOld u (List.mem_filter.mp h).1]

noncomputable abbrev chosen (i : Ix) := (S.source ((Q).get i) (List.get_mem Q i)).chosen
noncomputable abbrev extra (i : Ix) := auxList Z A S (List.get_mem Q i)
noncomputable def meterAt (i : Ix) :=
  DonorMeters.originalDonors (B₂.cut.guest i).out W (spreadRoot Z A (List.get_mem Q i))
    (chosen Z A S i) (extra Z A S i) (extra Z A S i)
noncomputable def meters : DonorMeters N :=
  ⟨(List.finRange d₀).flatMap (fun i => (B₂.meterAt Z A S i).incidences),
   (List.finRange d₀).flatMap (fun i => (B₂.meterAt Z A S i).selectedChildren),
   (List.finRange d₀).flatMap (fun i => (B₂.meterAt Z A S i).spreadChildren)⟩

private theorem flat_ledger (rows : List (Z.SpreadRow A S)) :
    (SpreadRow.ledger Z A S rows).sel=rows.flatMap (fun a => (a.fees Z A S).sel) ∧
    (SpreadRow.ledger Z A S rows).aux=rows.flatMap (fun a => (a.fees Z A S).aux) ∧
    (SpreadRow.ledger Z A S rows).clip=rows.flatMap (fun a => (a.fees Z A S).clip) := by
  induction rows with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a l ih => simp only [SpreadRow.ledger,Ledger.add,List.flatMap_cons,ih.1,ih.2.1,ih.2.2,and_self]

theorem child_bills :
    (B₂.meters Z A S).selectedChildren=(B₂.panel.bills Z A S).sel ∧
    (B₂.meters Z A S).spreadChildren=(B₂.panel.bills Z A S).aux := by
  unfold SpreadPanel.bills SpreadPanel.ordered
  rw [(flat_ledger Z A S _).1,(flat_ledger Z A S _).2.1,List.flatMap_map,List.flatMap_map]
  constructor
  · exact congrArg (List.flatMap · (List.finRange d₀)) (funext fun i =>
      B₂.same_bill Z A S i (childFee _ (spreadRoot Z A (List.get_mem Q i)) (chosen Z A S i)))
  · exact congrArg (List.flatMap · (List.finRange d₀)) (funext fun i =>
      B₂.same_bill Z A S i (childFee _ (spreadRoot Z A (List.get_mem Q i)) (extra Z A S i)))

include r in
theorem short_list (i : Ix) : (chosen Z A S i++extra Z A S i).length≤A.U.length/10^15 := by
  have h := List.get_mem Q i
  let J := S.source ((Q).get i) h
  let T := (G₁) i
  let C := A.M.original ((Q).get i) (label_sub Z A.M .spread h)
  have lo := DegreeLedger.sum_map_le (J.sample++J.extra++J.chosen) (fun _ => 10^50)
    (tipCount T) (fun u hu => (C.bounds u (J.support hu)).1)
  change mass _ (fun _ => 10^50)≤mass _ (tipCount T) at lo
  rw [mass_const,mass_append_exact,List.length_append] at lo
  have s := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
  have act := r.rates.active
  have up := J.chosenWeight.2
  rw [show Z.exceptionPassive.length=p by simp [exceptionPassive]] at up
  have up' := J.auxWeight.2
  have lt := Nat.div_le_self p AuxiliaryJ
  change (J.chosen++(J.sample++J.extra)).length≤_
  rw [List.length_append]
  dsimp only [T] at lo
  omega

private theorem bounded_sum {α : Type} {a b : Nat} (l : List α) (c e : α→Nat)
    (h : ∀ u,a*c u≤b*e u) : a*mass l c ≤ b*mass l e := by
  induction l with
  | nil => simp [mass]
  | cons u us ih =>
    change a*(c u+mass us c) ≤ b*(e u+mass us e)
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h u) ih

open Classical in
theorem billed_inc {w : Nat} {T : Tree} {H : Graph w} {live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H live) (V : List (Fin w)) (L : List (Fin T.order))
    (nd : L.Nodup) (d b : Nat) (bound : L.length≤b) (y : Fin w) :
    qStop d * forestLoad (prepay f V (DonorMeters.incidenceCost T L)) y ≤
      (qStop d+b)*forestLoad (prepay f V (clipped T d)) y := by
  simp only [forestLoad,prepay,mass,List.map_map,Function.comp_def]
  apply bounded_sum
  intro u
  split
  · have a := Nat.le_trans (DonorMeters.incidenceCost_le (T:=T) L u) bound
    have h : DonorMeters.incidenceCost T L u≤T.coreGraph.degree u :=
      AtomPrep.Decomp.neighbors_le_degree T.coreGraph u _ (nd.filter _)
        (fun _ hm => of_decide_eq_true (List.mem_filter.mp hm).2)
    exact Nat.le_trans (clipped_rescale a) (Nat.mul_le_mul_left _ (by unfold clipped; omega))
  simp

include r in
theorem incident_bound (y : Fin N) :
    forestLoad (B₂.meters Z A S).incidences y≤A.U.length/10^10 := by
  have L : q₀*forestLoad (B₂.meters Z A S).incidences y ≤
      (q₀+A.U.length/10^15)*forestLoad (B₂.panel.bills Z A S).clip y := by
    unfold SpreadPanel.bills SpreadPanel.ordered
    rw [(flat_ledger Z A S _).2.2,List.flatMap_map]
    unfold meters forestLoad
    dsimp only
    rw [mass_flat,mass_flat]
    apply bounded_sum
    intro i
    have nd : (chosen Z A S i++extra Z A S i).Nodup :=
      List.perm_append_comm.nodup_iff.mpr (S.source ((Q).get i) (List.get_mem Q i)).distinct
    change q₀*forestLoad (prepay (B₂.cut.guest i).out W
      (DonorMeters.incidenceCost ((G₁) i) (chosen Z A S i++extra Z A S i))) y≤_
    rw [B₂.same_bill Z A S i]
    exact billed_inc (B₂.panel.f i) W _ nd d₀ _ (short_list Z A S r i) y
  have upper : forestLoad (B₂.panel.bills Z A S).clip y≤q₀+q₀ := by
    simpa only [Ledger.add,List.append_nil] using B₂.caps.clip y
  have a := Nat.le_trans L (Nat.mul_le_mul_left _ upper)
  have small := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
  have active := r.rates.active
  have big := r.rates.positive
  have pos : 0<q₀ := by unfold qStop; omega
  have cap : 2*(q₀+A.U.length/10^15)≤A.U.length/10^10 := by unfold qStop; omega
  apply Nat.le_of_mul_le_mul_left _ pos
  exact Nat.le_trans a (calc
    _ = q₀*(2*(q₀+A.U.length/10^15)) := by rw [←Nat.mul_two]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ cap)

theorem child_bounds (y : Fin N) :
    forestLoad (B₂.meters Z A S).selectedChildren y≤410021*A.U.length ∧
    forestLoad (B₂.meters Z A S).spreadChildren y≤1101*p := by
  rw [(B₂.child_bills Z A S).1,(B₂.child_bills Z A S).2]
  have s := B₂.caps.sel y
  have a := B₂.caps.aux y
  simp only [Ledger.add,List.append_nil] at s a
  omega

include r in
theorem joint (D₀ : DonorMeters N)
    (degree : ∀ y,forestLoad D₀.incidences y≤A.U.length/250000+A.U.length/10^10)
    (sel : ∀ y,forestLoad D₀.selectedChildren y≤400000*A.U.length+10009*A.U.length)
    (spread : ∀ y,forestLoad D₀.spreadChildren y=0) :
    ((B₂.meters Z A S).append D₀).Caps A.U.length p := by
  constructor
  · intro y
    change mass (_++_) _ ≤ _
    rw [mass_append_exact]
    change forestLoad (B₂.meters Z A S).incidences y + forestLoad D₀.incidences y ≤ _
    have a := B₂.incident_bound Z A S r y
    have b := degree y
    omega
  · intro y
    change mass (_++_) _ ≤ _
    rw [mass_append_exact]
    change forestLoad (B₂.meters Z A S).selectedChildren y + forestLoad D₀.selectedChildren y ≤ _
    have a := (B₂.child_bounds Z A S y).1
    have b := sel y
    omega
  intro y
  change mass (_++_) _ ≤ _
  rw [mass_append_exact]
  change forestLoad (B₂.meters Z A S).spreadChildren y + forestLoad D₀.spreadChildren y ≤ _
  rw [spread]
  have a := (B₂.child_bounds Z A S y).2
  omega

end ActiveSpread
end BHPT.SmallCore.Regular.Layout
