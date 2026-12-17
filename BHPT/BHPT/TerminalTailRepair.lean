module
public import BHPT.TerminalTailColumn
public import BHPT.TerminalRepairTransfer

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {v g c : Nat}

namespace TailProbe
variable (T : TailProbe v g c)

noncomputable def seen (G : Graph v) (M : Fin g×Fin v→Bool) : Rat :=
  ((tailIndex G M T.host T.guest).map T.weight).sum

def model (edge : Fin v→Rat) (slot : Fin v→Rat) : Rat :=
  ((List.finRange v).map fun z => edge z*slot z*T.weight z).sum

/-- The actual sum changes at most once per affected host, even if
the same vertex is both a physical and a guest-mask loss. -/
theorem correction (G R : Graph v) (M A : Fin g×Fin v→Bool)
    (blocked : List (Fin v))
    (slot : ∀ z,z∉blocked→A (T.guest,z)=M (T.guest,z)) :
    Box (T.seen R A-T.seen G M)
      (((changedNeighbors R G T.host).length:Rat)+(blocked.length:Rat)) := by
  classical
  let L := changedNeighbors R G T.host++blocked
  let W := List.finRange v
  let bad (x : Fin v) := decide (x∈L)
  let a (x : Fin v) := decide (R.Adj T.host x ∧ A (T.guest,x)=true)
  let b (x : Fin v) := decide (G.Adj T.host x ∧ M (T.guest,x)=true)
  change Box (((W.filter a).map T.weight).sum-((W.filter b).map T.weight).sum) _
  rw [sum_filter_as_ite W a T.weight,sum_filter_as_ite W b T.weight,←rat_sum_map_sub]
  have d (x : Fin v) (_ : x∈W) :
      Box ((if a x then T.weight x else 0)-(if b x then T.weight x else 0)) (if bad x then 1 else 0) := by
    by_cases m : x∈L
    · change Box _ (if decide (x∈L) then 1 else 0)
      simp only [decide_eq_true m,ite_true]
      have q := T.bound x
      cases h : a x <;> cases k : b x <;> simp only [*,ite_true,ite_false,Bool.false_eq_true]
      all_goals exact ⟨by have g:=q.1; have t:=q.2; grind,by have g:=q.1; have t:=q.2; grind⟩
    · have e₁ : R.Adj T.host x ↔ G.Adj T.host x := by
        apply Classical.byContradiction
        intro h
        exact m (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩))
      have e₂ := slot x (fun h=>m (List.mem_append_right _ h))
      have e : a x=b x := by unfold a b; rw [e₁,e₂]
      change Box _ (if decide (x∈L) then 1 else 0)
      simp only [e,decide_eq_false m,Bool.false_eq_true,ite_false,Rat.sub_self]
      exact ⟨by decide,Rat.le_refl⟩
  have p := sum_box _ _ _ d
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one] at p
  have cap := List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter bad) (l₂:=L)
    (fun x h => of_decide_eq_true (List.mem_filter.mp h).2)
  have r := Rat.natCast_le_natCast.mpr cap
  simp only [L,List.length_append,Rat.natCast_add] at r
  exact p.weaken r

theorem normalized_finish (v0 : 0<v) (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (R : Graph v) (A : Fin g×Fin v→Bool) (edge slot : Fin v→Rat)
    (blocked : List (Fin v)) (f e : Rat)
    (chosen : Box (scoreOf ((T.column v0).late P d k ω) σ-(T.column v0).Estimate P) e)
    (forecast : Box ((T.column v0).Estimate P-(v:Rat)⁻¹*T.model edge slot) f)
    (slotLoss : ∀ z,z∉blocked→A (T.guest,z)=
      rawTerminalSlots P (fun a=>P.bank.portState P.rounds d k a ω) σ T.ink (T.guest,z)) :
    Box (T.seen R A-T.model edge slot)
      ((e+f)*(v:Rat)+((changedNeighbors R
        (rawTerminalGraph P (fun a=>P.bank.portState P.rounds d k a ω) σ T.ink) T.host).length:Rat)+
         (blocked.length:Rat)) := by
  let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d k a ω
  let G := rawTerminalGraph P st σ T.ink
  let M := rawTerminalSlots P st σ T.ink
  have pre := chosen.add forecast
  have e0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have p := pre.mul (show Box (v:Rat) (v:Rat) from ⟨by grind,Rat.le_refl⟩)
  have pay := T.actual v0 P d k ω σ
  change scoreOf ((T.column v0).late P d k ω) σ=(v:Rat)⁻¹*T.seen G M at pay
  rw [pay] at p
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have eq : (((v:Rat)⁻¹*T.seen G M-(T.column v0).Estimate P)+
      ((T.column v0).Estimate P-(v:Rat)⁻¹*T.model edge slot))*(v:Rat)=T.seen G M-T.model edge slot := by grind
  rw [eq] at p
  have correction := T.correction G R M A blocked slotLoss
  have h := p.add correction
  have out : T.seen G M-T.model edge slot+(T.seen R A-T.seen G M)=T.seen R A-T.model edge slot := by grind
  rw [out] at h
  exact h.weaken (by grind)

end TailProbe

end BHPT.TerminalMoments
