module
public import BHPT.SmallCoreExceptionalLightSourceNames

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open SafePairs

theorem rowMass_mul_right {α : Type} (L : List α) (f : α→Rat) (y : Rat) :
    rowMass L (fun u=>f u*y)=rowMass L f*y := by
  induction L with
  | nil => exact (Rat.zero_mul _).symm
  | cons u L ih =>
    change f u*y+rowMass L (fun a=>f a*y)=(f u+rowMass L f)*y
    rw [ih,Rat.add_mul]

theorem rowMass_ofNat_mass {α : Type} (L : List α) (f : α→Nat) :
    rowMass L (fun u=>(f u:Rat))=(mass L f:Rat) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    change (f u:Rat)+rowMass L (fun a=>(f a:Rat))=((f u+mass L f:Nat):Rat)
    rw [Rat.natCast_add,ih]

theorem sum_perm_nat {L M : List Nat} (perm : L.Perm M) : L.sum=M.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ eq => simp only [List.sum_cons,eq]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ p q => exact p.trans q

theorem mass_filter_partition {α : Type} (L : List α) (ok avail : α→Bool) (f : α→Nat)
    (live : ∀ u∈L,avail u=true→ok u=true) :
    mass (L.filter ok) f =
      mass L (fun u=>if avail u then f u else 0)+mass (L.filter (fun u=>ok u && !avail u)) f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have t := ih (fun u h=>live u (List.mem_cons_of_mem _ h))
    have good := live a List.mem_cons_self
    unfold mass at t
    cases h : avail a <;> cases q : ok a <;> simp [mass,h,q] at good ⊢ <;> omega

end BHPT.SmallCore.ExceptionalSelected.Light

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
  {Q W qBan wBan : List (Fin (m+1+p))}
  {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

noncomputable def nameCellMass (x : Fin (m+1+p)) : Nat := by
  classical
  exact mass (J.originalSelected.filter (fun u=>decide (x∈J.cell u))) (tipCount T)

noncomputable def enteredMean (x : Fin (m+1+p)) : Rat :=
  rowMass (B.originalEntries Z) (fun e=>e.center (fun v=>(if v.label=x then v.weight else 0:Nat)))

theorem entered_cell_partition (x : Fin (m+1+p)) :
    nameCellMass Z (J:=J) x =
      mass (B.originalEntries Z) (fun e=>if x∈e.keys then tipCount T e.originalName else 0)+
        mass (B.missedSources Z x) (tipCount T) := by
  classical
  let L := B.originalEntries Z
  have names : mass (L.filter (fun e=>decide (x∈J.cell e.originalName))) (fun a=>tipCount T a.originalName)
      =nameCellMass Z (J:=J) x := by
    unfold nameCellMass mass
    change (((L.filter (fun e=>decide (x∈J.cell e.originalName))).map
      ((tipCount T) ∘ Tape.Entry.originalName))).sum=_
    let q := fun u : Fin T.order=>decide (x∈J.cell u)
    change (((L.filter (q ∘ Tape.Entry.originalName)).map
      ((tipCount T) ∘ Tape.Entry.originalName))).sum=_
    rw [←List.map_map,←List.filter_map]
    have perm := ((B.entered_selected Z).filter q).map (tipCount T)
    exact sum_perm_nat perm
  have part := mass_filter_partition L (fun e=>decide (x∈J.cell e.originalName))
    (fun e=>decide (x∈e.keys)) (fun e=>tipCount T e.originalName)
    (fun e em h=>decide_eq_true ((B.entered_cell Z e em).1 (of_decide_eq_true h)))
  rw [names] at part
  have pred : (fun (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p)) =>
      decide (x∈J.cell e.originalName) && !decide (x∈e.keys)) =
      (fun e=>decide (x∈J.cell e.originalName ∧ x∉e.keys)) := by
    funext e
    by_cases q : x∈J.cell e.originalName <;> by_cases b : x∈e.keys <;> simp [q,b]
  rw [pred] at part
  simpa only [missedSources,mass,List.map_map,Function.comp_def,decide_eq_true_eq] using part

/-- One uniform actual adaptive menu is paid exactly against the
available original sources. The lower bound loses precisely the
weighted missing original names, not every vertex of the guest. -/
theorem entered_single_bounds (x : Fin (m+1+p)) (lo hi : Nat)
    (lower : ∀ e∈B.originalEntries Z,lo≤e.keys.length)
    (upper : ∀ e∈B.originalEntries Z,e.keys.length≤hi) :
    (B.enteredMean Z x)*(lo:Rat)≤(nameCellMass Z (J:=J) x:Rat) ∧
    (nameCellMass Z (J:=J) x:Rat)≤(B.enteredMean Z x)*(hi:Rat)+(mass (B.missedSources Z x) (tipCount T):Rat) := by
  let L := B.originalEntries Z
  let f := fun (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p)) =>
    e.center (fun v=>(if v.label=x then v.weight else 0:Nat))
  let wt := fun (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p))=>
    if x∈e.keys then tipCount T e.originalName else 0
  have step (e) (em : e∈L) :
      f e*(lo:Rat)≤(wt e:Rat) ∧ (wt e:Rat)≤f e*(hi:Rat) := by
    unfold f wt
    rw [B.entered_single Z e em x]
    by_cases atKey : x∈e.keys
    · simp only [atKey,ite_true]
      have den0 : (0:Rat)<(e.keys.length:Rat) := Rat.natCast_pos.mpr e.positive
      have nonneg : 0≤(tipCount T e.originalName:Rat)/(e.keys.length:Rat) :=
        Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr den0))
      have l := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (lower e em)) nonneg
      have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (upper e em)) nonneg
      rw [Rat.div_mul_cancel (Rat.ne_of_gt den0)] at l h
      exact ⟨l,h⟩
    · simp [atKey]
  have l := rowMass_le L (fun e=>f e*(lo:Rat)) (fun e=>(wt e:Rat)) (fun e em=>(step e em).1)
  have h := rowMass_le L (fun e=>(wt e:Rat)) (fun e=>f e*(hi:Rat)) (fun e em=>(step e em).2)
  rw [rowMass_mul_right,rowMass_ofNat_mass] at l h
  change B.enteredMean Z x*(lo:Rat)≤_ ∧ _≤B.enteredMean Z x*(hi:Rat)+_
  have eq := congrArg (fun q : Nat => (q:Rat)) (B.entered_cell_partition Z x)
  rw [Rat.natCast_add] at eq
  have n : 0≤(mass (B.missedSources Z x) (tipCount T):Rat) := Rat.natCast_nonneg
  change B.enteredMean Z x*(lo:Rat)≤(mass L wt:Rat) at l
  change (mass L wt:Rat)≤B.enteredMean Z x*(hi:Rat) at h
  grind

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
