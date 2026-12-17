module
public import BHPT.SmallCoreSelectedSideRead
public import BHPT.SmallCoreSelectedNativeTipClosure
public import BHPT.SmallCoreOriginalSelectedWorldJoin

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
    (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "S" => (Z.exceptionPassive++A.U)
local notation "T" => (fun i : Fin K =>Z.exceptionalFamily (A.U.get i))
local notation "C" => (SelectedInputFamily.cells Z A)

private theorem flat_each {α γ : Type} (L : List α) {f g : α→List γ}
    (exact : ∀ x∈L,(f x).Perm (g x)) : (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => exact .nil
  | cons a as ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (exact a List.mem_cons_self).append (ih (fun x h=>exact x (List.mem_cons_of_mem _ h)))

private theorem old_complete (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3) (i : Fin K) :
    (((SelectedInputFamily.roster Z A (P.family Z A) kind)).old i).Nodup ∧ ((SelectedInputFamily.roster Z A (P.family Z A) kind)).old i⊆(T i).coreLabels := by
  have full := ((P.family Z A).row i).date.allCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have names := ((P.family Z A).row i).date.oldNames
  refine ⟨names.nodup_iff.mp (List.nodup_append.mp full).1,?_⟩
  intro u hu
  exact ((P.family Z A).row i).date.allCore.mem_iff.mp
    (List.mem_append_left _ (names.mem_iff.mpr hu))

theorem old_tip_read (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3) (U : List (Fin N)) (i : Fin K) :
    (prepay (HeavyDateRoster.jobs Z (SelectedInputFamily.roster Z A (P.family Z A) kind) C i).seed U (tipCount (T i))).Perm (tipChargeOn (((SelectedInputFamily.roster Z A (P.family Z A) kind)).image i) U) := by
  have read := PartialEmbedding.prepay_reindexed (HeavyDateRoster.jobs Z (SelectedInputFamily.roster Z A (P.family Z A) kind) C i).seed (((SelectedInputFamily.roster Z A (P.family Z A) kind)).image i)
    (P.reseed_names Z A kind i) (fun _ _=>rfl) U (tipCount (T i))
  exact read.trans (prepay_eq_tipChargeOn (((SelectedInputFamily.roster Z A (P.family Z A) kind)).image i) U (P.old_complete Z A kind i).1 (P.old_complete Z A kind i).2)

theorem initial_tips_eq_old (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3) :
    (P.initialTipQuote Z A kind).Perm ((List.finRange K).flatMap (fun i=>tipChargeOn (((SelectedInputFamily.roster Z A (P.family Z A) kind)).image i) W)) := by
  unfold initialTipQuote beginningRows
  rw [List.flatMap_map]
  apply flat_each
  intro i _
  exact P.old_tip_read Z A kind W i

theorem original_panel_tip_cap (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3) {k : Nat}
    (done : List ((i : Fin K)×HeavyDateRoster.CompletedRow Z (SelectedInputFamily.roster Z A (P.family Z A) kind) C A.U W i))
    (names : (done.map Sigma.fst).Perm (List.finRange K)) (nk : n≤k)
    (liveLoad : ∀ x∈A.U,forestLoad (done.flatMap (fun u=>u.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))) x≤10300*K) :
    ∀ x∈S,forestLoad (done.flatMap (fun u=>tipCharge u.2.placed S)) x≤k := by
  have off : ∀ x∈W,x∉S := by
    intro x hw hx
    cases List.mem_append.mp hx with
    | inl hp => exact (List.nodup_append.mp Z.exception_separate).2.2 _ (List.mem_append_right _ hp) _ hw rfl
    | inr hq => exact (List.nodup_append.mp Z.exception_separate).2.2 _ (List.mem_append_left _ (A.peel.remain hq)) _ hw rfl
  have oldbill : ((List.finRange K).flatMap (fun i=>tipChargeOn (((SelectedInputFamily.roster Z A (P.family Z A) kind)).image i) S)).Perm
      (P.ledger.flatMap (fun q=>q.2.auxiliary)) := by
    have read (i : Fin K) : (tipChargeOn (((SelectedInputFamily.roster Z A (P.family Z A) kind)).image i) S).Perm ((P.family Z A).row i).primitive.auxiliary := by
      have before := P.old_tip_read Z A kind S i
      rw [P.quote_auxiliary Z A kind i S off] at before
      have entire : (((P.family Z A).row i).primitive.auxiliary.filter (fun a=>decide (a.1∈S)))=
          ((P.family Z A).row i).primitive.auxiliary := by
        apply List.filter_eq_self.mpr
        intro a ha
        have exact := (P.safe _ (P.primitive_row Z A i ▸ P.literal_mem Z A i)).2 a ha
        exact decide_eq_true (((List.perm_append_comm).mem_iff.mp exact))
      rwa [entire,List.perm_comm] at before
    have old := flat_each (List.finRange K) (fun i _=>read i)
    have ledger := (P.primitive_order Z A).flatMap_right (fun r=>r.2.auxiliary)
    rw [List.flatMap_map] at ledger
    exact old.trans ledger
  have newer : (done.flatMap (fun d=>tipDelta d.2.placed S (((SelectedInputFamily.roster Z A (P.family Z A) kind)).old d.1))).Perm
      (done.flatMap (fun d=>d.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))) :=
    flat_each done (fun d _=>d.2.selected_delta Z (SelectedInputFamily.roster Z A (P.family Z A) kind) S (fun _ h=>List.mem_append_right _ h) off)
  have split := (Z.completed_tip_ledger (SelectedInputFamily.roster Z A (P.family Z A) kind) S done names).symm.trans (newer.append oldbill)
  intro x _
  have newload : forestLoad (done.flatMap (fun d=>d.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))) x≤10300*K := by
    by_cases hu : x∈A.U
    · exact liveLoad x hu
    · unfold forestLoad mass
      have zero : ((done.flatMap (fun d=>d.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))).map
          (fun k=>if k.fst=x then k.snd else 0))=
          (done.flatMap (fun d=>d.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))).map (fun _=>0) := by
        apply List.map_congr_left
        intro d dm
        obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp dm
        obtain ⟨u,um,rfl⟩ := List.mem_map.mp hm
        have h : a.2.placed.image u≠x := fun he=>hu (he ▸ a.2.selected u um)
        simp [h]
      rw [zero]
      change mass (done.flatMap (fun d=>d.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))) (fun _=>0)≤_
      rw [mass_const]
      omega
  have read := DonorMeters.forestLoad_perm split x
  unfold forestLoad at read
  rw [mass_append_exact] at read
  have old := P.price x
  have count := Z.actual_roster_length A.peel
  have thin := Nat.le_trans (Nat.mul_le_mul_left (10^220) (Nat.le_trans count (Nat.le_add_right _ _))) (Paper.actual_width Z)
  have scalar := Nat.mul_le_mul_right K (show (10^33+10300:Nat)≤10^220 by decide +kernel)
  rw [Nat.add_mul] at scalar
  change forestLoad (done.flatMap (fun u=>tipCharge u.2.placed S)) x=
    forestLoad (done.flatMap (fun d=>d.2.selectedBill Z (SelectedInputFamily.roster Z A (P.family Z A) kind))) x+auxiliaryPrice P.ledger x at read
  omega

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
    (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "T" => (fun i : Fin K =>Z.exceptionalFamily (A.U.get i))
local notation "C" => (SelectedInputFamily.cells Z A)

theorem original_donor_tip_cap (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3) {k : Nat}
    {head tail : Z.HeavyWorld K} {floor : Nat} {heavyIds lightIds : List (Fin K)}
    (h : HeavyDateRoster.TracedRun Z (SelectedInputFamily.roster Z A (P.family Z A) kind) C A.U W floor heavyIds head tail)
    {startL upto : Z.LightWorld (t:=K)}
    (l : Z.LightRun (HeavyDateRoster.jobs Z (SelectedInputFamily.roster Z A (P.family Z A) kind) C) A.U W lightIds startL upto)
    (all : (((h.completed Z).map Sigma.fst)++((l.completedRows Z tail.pairs).map Sigma.fst)).Perm
        (List.finRange K))
    (entry : startL.invoice.Perm ((h.completed Z).flatMap (fun d=>d.2.tips)++P.initialTipQuote Z A kind))
    (budget : ∀ y∈W,forestLoad upto.invoice y≤Paper.actualOldSlack n+k/2) :
    ∀ y∈W,forestLoad (((h.completed Z)++(l.completedRows Z tail.pairs)).flatMap
        (fun d=>tipCharge d.2.placed W)) y≤Paper.actualOldSlack n+k/2 := by
  let hrows := h.completed Z
  let lrows := l.completedRows Z tail.pairs
  let H₁ := hrows.flatMap (fun d=>d.2.tips)
  let L₁ := lrows.flatMap (fun d=>d.2.tips)
  let old := P.initialTipQuote Z A kind
  have order : (L₁++(H₁++old)).Perm ((H₁++L₁)++old) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=L₁) (l₂:=H₁)).append_right old
  have lookup : (H₁++L₁).Perm ((hrows++lrows).flatMap (fun d=>tipDelta d.2.placed W (((SelectedInputFamily.roster Z A (P.family Z A) kind)).old d.1))) := by
    rw [←List.flatMap_append]
    exact flat_each (hrows++lrows) (fun d _=>d.2.tips_to_delta Z (SelectedInputFamily.roster Z A (P.family Z A) kind))
  have complete := Z.completed_tip_ledger (SelectedInputFamily.roster Z A (P.family Z A) kind) W (hrows++lrows) (by simpa only [List.map_append,hrows,lrows] using all)
  have actual := (l.exact_invoice Z (SelectedInputFamily.roster Z A (P.family Z A) kind) tail.pairs).trans ((entry.append_left L₁).trans
    (order.trans ((lookup.append (P.initial_tips_eq_old Z A kind)).trans complete)))
  intro y hy
  rw [←DonorMeters.forestLoad_perm actual]
  exact budget y hy

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
