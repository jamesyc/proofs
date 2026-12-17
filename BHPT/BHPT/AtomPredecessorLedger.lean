module
public import BHPT.AtomAnchorKernel

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {α β γ : Type}

/-- Each role is charged to its actual earlier ancestors, including
a bridge predecessor even when it has no direct-tag multiplier.
The ambient labels need not yet be revealed. -/
def predecessorTickets (R : List β) (dep : β→List α) : List (β×α) :=
  R.flatMap fun r => (dep r).map fun z => (r,z)

def weightedLoss (R : List β) (dep : β→List α) (w : β→Rat) (bad : α→Bool) : Rat :=
  (R.map fun r => if (dep r).any bad then w r else 0).sum

def ticketWeight (T : List (β×α)) (w : β→Rat) (bad : α→Bool) : Rat :=
  (T.map fun t => if bad t.2 then w t.1 else 0).sum

private theorem sum_flatmap (R : List β) (f : β→List γ) (p : γ→Rat) :
    ((R.flatMap f).map p).sum=(R.map fun r => ((f r).map p).sum).sum := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem any_weight (L : List α) (bad : α→Bool) (u : Rat) (u0 : 0≤u) :
    (if L.any bad then u else 0)≤(L.map fun a => if bad a then u else 0).sum := by
  rw [←sum_filter_as_ite,rat_sum_const]
  cases h : L.any bad
  · change (0:Rat)≤((L.filter bad).length:Rat)*u
    exact Rat.mul_nonneg Rat.natCast_nonneg u0
  · obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp h
    have mem : x∈L.filter bad := List.mem_filter.mpr ⟨hx,hb⟩
    have z : 1≤(L.filter bad).length := by
      cases hs : L.filter bad with
      | nil => rw [hs] at mem; cases mem
      | cons a T => simp
    have e := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr z) u0
    simpa only [Rat.natCast_ofNat,Rat.one_mul,ite_true] using e

theorem lost_roles_paid_by_tickets (R : List β) (dep : β→List α) (w : β→Rat)
    (bad : α→Bool) (w0 : ∀ r∈R,0≤w r) :
    weightedLoss R dep w bad≤ticketWeight (predecessorTickets R dep) w bad := by
  unfold weightedLoss ticketWeight predecessorTickets
  rw [sum_flatmap]
  simp only [List.map_map,Function.comp_def]
  exact rat_sum_map_le R _ _ (fun r hr => any_weight (dep r) bad (w r) (w0 r hr))

theorem per_role_ticket_budget (R : List β) (dep : β→List α) (w : β→Rat) (k : Nat)
    (w0 : ∀ r∈R,0≤w r) (degree : ∀ r∈R,(dep r).length≤k) :
    ticketWeight (predecessorTickets R dep) w (fun _ => true)≤(k:Rat)*(R.map w).sum := by
  unfold ticketWeight predecessorTickets
  rw [sum_flatmap,←rat_sum_map_scale]
  simp only [List.map_map,Function.comp_def,ite_true]
  apply rat_sum_map_le
  intro r hr
  rw [rat_sum_const]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (degree r hr)) (w0 r hr)

variable [DecidableEq α]

private theorem sum_at_one (F : List α) (nd : F.Nodup) (a : α) (h : a∈F) (u : Rat) :
    (F.map fun b => if decide (b=a) then u else 0).sum=u := by
  rw [←sum_filter_as_ite]
  have p : (F.filter fun b => decide (b=a)).Perm [a] :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
      (fun b => by
        simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
        exact ⟨And.right,fun x => ⟨x.symm ▸ h,x⟩⟩)
  rw [rat_sum_perm p]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

def ancestorCharge (T : List (β×α)) (w : β→Rat) (a : α) : Rat :=
  (T.map fun t => if decide (a=t.2) then w t.1 else 0).sum

/-- Once the ancestor images are exposed, measure loss using the
weighted mass at the relevant names. The set may be adaptive: this
identity is pathwise, not a conditional independence claim. -/
theorem grouped_predecessor_tickets (F : List α) (nd : F.Nodup) (T : List (β×α))
    (coverage : ∀ t∈T,t.2∈F) (w : β→Rat) (bad : α→Bool) :
    ticketWeight T w bad=(F.map fun a => if bad a then ancestorCharge T w a else 0).sum := by
  unfold ticketWeight ancestorCharge
  have eq (a : α) : (if bad a then (T.map fun t => if decide (a=t.2) then w t.1 else 0).sum else 0) =
      (T.map fun t => if decide (a=t.2) then (if bad a then w t.1 else 0) else 0).sum := by
    cases h : bad a
    · simp only [Bool.false_eq_true,ite_false,ite_self,rat_sum_const,Rat.mul_zero]
    · rfl
  rw [List.map_congr_left (fun a _ => eq a),rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have e (a : α) : (if decide (a=t.2) then (if bad a then w t.1 else 0) else 0)=
      (if decide (a=t.2) then (if bad t.2 then w t.1 else 0) else 0) := by
    by_cases h : a=t.2 <;> simp [h]
  rw [List.map_congr_left (fun a _ => e a),sum_at_one F nd t.2 (coverage t ht)]

end BHPT.AtomPrep
