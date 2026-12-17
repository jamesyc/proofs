module
public import BHPT.SmallCoreExceptionalLightGuard
public import BHPT.SmallCoreExceptionalLightPaid
public import BHPT.SmallCoreExceptionalHeavyCompletedRows

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected.Light ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} (pairs : HeavyPairBook t (Fin (m+1+p)))

open HeavyDateRoster in
noncomputable def LightRun.completedRows :
    {I : List (Fin t)}→{S U : Z.LightWorld (t:=t)}→
    Z.LightRun (jobs Z A cols) Q W I S U→List (Σ i,CompletedRow Z A cols Q W i)
  | _,_,_,.done _ => []
  | _,S,_,.step (i:=i) _ B rest =>
    ⟨i,CompletedRow.ofPostNative Z A (S.postNative Z (jobs Z A cols) pairs i B)⟩ ::
      LightRun.completedRows rest

open HeavyDateRoster in
theorem LightRun.completed_ids {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (L : Z.LightRun (jobs Z A cols) Q W I S U) :
    (L.completedRows Z pairs).map Sigma.fst=I := by
  induction L with
  | done => rfl
  | step _ _ _ ih => exact congrArg (List.cons _) ih

open HeavyDateRoster in
theorem LightRun.completed_debits {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (L : Z.LightRun (jobs Z A cols) Q W I S U) :
    U.history.Perm (S.history++(L.completedRows Z pairs).flatMap (fun a=>a.2.deltas)) := by
  induction L with
  | done => simp [completedRows]
  | step _ B _ ih =>
    apply ih.trans
    rw [completedRows,List.flatMap_cons,←List.append_assoc]
    exact B.paid.append_right _

namespace HeavyDatedJob.LightChoice.Payment
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))} {qBan wBan : List (Fin (m+1+p))}
  {K : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (L : K.Payment)

theorem original_overlap (x y : Fin (m+1+p)) (ym : y∈Q) (apart : x≠y)
    (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) :
    mass L.original.events (fun e=>increment e.before x y e.label e.weight)=
      if y∈J.fullLive.map L.original.last.frame.image then
        forestLoad (J.originalSelected.map (fun u=>(L.original.last.frame.image u,tipCount T u))) x else 0 := by
  have bill := paid_overlap K.walk J.originalSelected J.originalAux x y apart
    (J.tagged_original Z) J.fixedAux L.original.draws L.original.events L.original.last L.original.read
  have zero : Light.load (siteBook (J.seed.reopenOwn (Z.internalDebits++E)) J.originalSelected J.originalAux) x=0 := by
    rw [site_book_weight]
    have e : J.old.filter (fun u=>decide (u∈J.originalSelected))=[] :=
      List.filter_eq_nil_iff.mpr (fun u um hd=>J.selected_not_old Z u (of_decide_eq_true hd) um)
    rw [e]
    rfl
  have old0 : overlap (siteBook (J.seed.reopenOwn (Z.internalDebits++E))
      J.originalSelected J.originalAux) x y=0 := by
    simp [Light.overlap,zero]
  rw [old0,Nat.add_zero] at bill
  let out := siteBook L.original.last.frame J.originalSelected J.originalAux
  have occ : planted out y ↔ y∈J.fullLive.map L.original.last.frame.image := by
    unfold planted out siteBook
    rw [List.map_map]
    constructor
    · intro h
      obtain ⟨u,um,e⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨u,(List.mem_filter.mp um).1,e⟩
    · intro h
      obtain ⟨u,um,e⟩ := List.mem_map.mp h
      have resident := (L.creditAfter Z oldQ off).visible u um (e.symm ▸ ym)
      have r := List.mem_append.mp resident
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨um,decide_eq_true r⟩,e⟩
  have weight : Light.load out x=
      forestLoad (J.originalSelected.map (fun u=>(L.original.last.frame.image u,tipCount T u))) x := by
    have e := paid_load K.walk J.originalSelected J.originalAux x (J.tagged_original Z) J.fixedAux
      L.original.draws L.original.events L.original.last L.original.read
    rw [zero,Nat.add_zero] at e
    exact e.symm.trans (L.head_read Z x)
  change mass L.original.events _=overlap out x y at bill
  rw [bill,Light.overlap,weight]
  by_cases h : planted out y
  · rw [ite_eq_left h,ite_eq_left (occ.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun yes=>h (occ.mpr yes))]

end HeavyDatedJob.LightChoice.Payment
end BHPT.SmallCore.Regular.Layout
