module
public import BHPT.SmallCoreExceptionalDonorOmissions
public import BHPT.SmallCoreExceptionalLightCellWalk
public import BHPT.SmallCoreExceptionalLightNative
public import BHPT.SmallCoreExceptionalLightMean

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner

/-- With no pair blacklist, the exact light menu omits a prescribed
label only because that original guest already uses it or because an
actually paid edge blocks its true prior donor parent. -/
theorem physical_omission {T : Tree} {D : List (Edge w)} {L : List (Fin T.order)}
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) L)
    (s root : Fin T.order) (Q W C : List (Fin w))
    (parent : ∀ u∈L,T.graph.Adj s u→
      u∈T.coreLabels ∧ T.graph.depth root u<T.graph.depth root s ∧ P.image u∈W)
    (split : ∀ h∈W,h∉Q) (inQ : C⊆Q) (x : Fin w) (xc : x∈C)
    (missed : x∉(centerChoices P s Q []).filter (fun y=>decide (y∈C))) :
    x∈L.map P.image ∨
      ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth root u<T.graph.depth root s ∧
        P.image u∈targetsInto D W x := by
  classical
  by_cases used : x∈L.map P.image
  · exact .inl used
  · have dx : ¬∀ u∈L,T.graph.Adj s u→(debitForest (Edge.graphComplete w) D).Adj x (P.image u) := by
      intro z
      apply missed
      exact List.mem_filter.mpr ⟨mem_forestChoices.mpr
        ⟨mem_maskForest.mpr ⟨inQ xc,by simp⟩,used,z⟩,decide_eq_true xc⟩
    simp only [Classical.not_forall] at dx
    obtain ⟨u,um,edge,contact⟩ := dx
    obtain ⟨core,earlier,donor⟩ := parent u um edge
    have ne : x≠P.image u := fun e=>split _ donor (e ▸ inQ xc)
    exact .inr ⟨u,core,T.graph.adj_symm edge,earlier,old_target_into (no_contact_is_paid ne contact) donor⟩

/-- For a single light row, group the previously-present-head and
later-head terms against different physical invoices. No overlapping
pair or auxiliary contribution is charged twice. -/
theorem pair_means_of_row {T : Tree} (marks : List (NamedEvent T w)) (x y : Fin w)
    (ended : Book w) (eachFloor : Nat)
    (sameOcc : ∀ e∈marks,planted e.before y→planted ended y)
    (sameWeight : ∀ e∈marks,load e.before x≤load ended x)
    (price : NamedEvent T w→Rat)
    (favour : ∀ e∈marks,price e≤
      if planted e.before y then (e.weight:Rat)/(eachFloor:Rat)
      else (load e.before x:Rat)/(eachFloor:Rat))
    (floor0 : 0<eachFloor) :
    SafePairs.rowMass marks price≤
      (if planted ended y then (mass marks NamedEvent.weight:Rat)/(eachFloor:Rat) else 0)+
        ((marks.length*load ended x:Nat):Rat)/(eachFloor:Rat) := by
  open SafePairs in
  let f := ((eachFloor:Nat):Rat)
  have f0 : 0<f := Rat.natCast_pos.mpr floor0
  have r0 := Rat.le_of_lt (Rat.inv_pos.mpr f0)
  let main := fun e : NamedEvent T w=>(if planted ended y then (e.weight:Rat)/f else 0)
  let extra := (load ended x:Rat)/f
  have point (e : NamedEvent T w) (em : e∈marks) : price e≤main e+extra := by
    have h := favour e em
    by_cases b : planted e.before y
    · rw [ite_eq_left b] at h
      have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=load ended x)) r0
      unfold main
      rw [ite_eq_left (sameOcc e em b)]
      apply Rat.le_trans h
      have a : (e.weight:Rat)/f+0≤(e.weight:Rat)/f+extra := Rat.add_le_add_left.mpr nn
      simpa only [Rat.add_zero] using a
    · rw [ite_eq_right b] at h
      have l := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (sameWeight e em)) r0
      have n : 0≤main e := by
        unfold main
        split
        · exact Rat.mul_nonneg Rat.natCast_nonneg r0
        · exact Rat.le_refl
      apply Rat.le_trans (Rat.le_trans h l)
      have a : 0+extra≤main e+extra := Rat.add_le_add_right.mpr n
      simpa only [extra,Rat.div_def,Rat.zero_add] using a
  have pay := SafePairs.rowMass_le marks price (fun e=>main e+extra) point
  have splitRow (L : List (NamedEvent T w)) :
      SafePairs.rowMass L (fun e=>main e+extra)=SafePairs.rowMass L main+(L.length:Rat)*extra := by
    induction L with
    | nil => change 0=0+(0:Rat)*extra; rw [Rat.zero_mul,Rat.add_zero]
    | cons e rest ih =>
      change main e+extra+SafePairs.rowMass rest (fun e=>main e+extra)=main e+SafePairs.rowMass rest main+((rest.length+1:Nat):Rat)*extra
      rw [ih,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
      grind
  rw [splitRow] at pay
  have exactMain (L : List (NamedEvent T w)) : SafePairs.rowMass L main=
      if planted ended y then (mass L NamedEvent.weight:Rat)/f else 0 := by
    induction L with
    | nil =>
      change 0=(if planted ended y then (0:Rat)/f else 0)
      split <;> simp [Rat.div_def]
    | cons e rest ih =>
      change main e+SafePairs.rowMass rest main=(if planted ended y then ((e.weight+mass rest NamedEvent.weight:Nat):Rat)/f else 0)
      rw [ih,Rat.natCast_add]
      unfold main
      by_cases h : planted ended y
      · simp only [h,ite_true,Rat.div_def,Rat.add_mul]
      · simp only [h,ite_false,Rat.zero_add]
  rw [exactMain] at pay
  unfold extra at pay
  rw [Rat.natCast_mul]
  simp only [Rat.div_def] at pay ⊢
  simpa only [f,←Rat.mul_assoc] using pay

end BHPT.SmallCore.ExceptionalSelected.Light
