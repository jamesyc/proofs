module
public import BHPT.PinUniformWidth

@[expose] public section

namespace BHPT.AtomPrep.PinSample

open Coins Nibble TerminalMoments
variable {α : Type} [DecidableEq α]

def weightedAt (w : Fin n→Rat) (target : α) (sites : List α) : Rat :=
  ((List.finRange n).map (fun i => w i*atSlot target i.val sites)).sum

theorem weighted_at_expect (A : List α) (n : Nat) (nd : A.Nodup) (fit : n≤A.length)
    (w : Fin n→Rat) (target : α) (mem : target∈A) :
    takeMean A n (weightedAt w target)=((List.finRange n).map w).sum*(A.length:Rat)⁻¹ := by
  unfold weightedAt
  rw [uniform_sum]
  have z (i : Fin n) : takeMean A n (fun sites => w i*atSlot target i.val sites)=
      (A.length:Rat)⁻¹*w i := by
    rw [uniform_scale,slot_uniform A n i.val nd fit i.isLt mem,Rat.mul_comm]
  rw [List.map_congr_left (fun i _ => z i),rat_sum_map_scale,Rat.mul_comm]

def valueAt (j : Nat) (f : α→Rat) (B : List α) : Rat :=
  (B[j]?).elim 0 f

private theorem sum_one_value (A : List α) (nd : A.Nodup) {x : α} (mem : x∈A) (f : α→Rat) :
    (A.map (fun a => f a*indicator (decide (x=a)))).sum=f x := by
  have e : (fun a => f a*indicator (decide (x=a)))=(fun a => if decide (x=a) then f a else 0) := by
    funext a
    by_cases h : x=a <;> simp [indicator,h,Rat.mul_zero,Rat.mul_one]
  rw [e,←sum_filter_as_ite]
  have p : (A.filter fun a => decide (x=a)).Perm [x] :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
      (fun a => by
        simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
        exact ⟨fun h => h.2.symm,fun h => ⟨h.symm ▸ mem,h.symm⟩⟩)
  rw [rat_sum_perm p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

/-- Arbitrary deterministic signed column coefficients are allowed
after the matching and all physical masks have been frozen. -/
theorem uniform_slot_observable (A : List α) (n j : Nat) (nd : A.Nodup)
    (fit : n≤A.length) (lt : j<n) (f : α→Rat) :
    takeMean A n (valueAt j f)=(A.map f).sum*(A.length:Rat)⁻¹ := by
  have exactSum : takeMean A n (valueAt j f)=
      takeMean A n (fun L => (A.map (fun a => f a*atSlot a j L)).sum) := by
    apply uniform_agreement A n nd fit
    intro L len no sub
    have h : j<L.length := by rw [len]; exact lt
    let a := L[j]'h
    have ha : a∈A := sub (List.getElem_mem h)
    have e : L[j]?=some a := List.getElem?_eq_some_iff.mpr ⟨h,rfl⟩
    unfold valueAt
    rw [e]
    have P : (fun b => f b*atSlot b j L)=(fun b => f b*indicator (decide (a=b))) := by
      funext b
      simp only [atSlot,e,Option.some.injEq]
    rw [P,sum_one_value A nd ha]
    rfl
  rw [exactSum,uniform_sum]
  have h a (ha : a∈A) : takeMean A n (fun L => f a*atSlot a j L)=(A.length:Rat)⁻¹*f a := by
    rw [uniform_scale,slot_uniform A n j nd fit lt ha,Rat.mul_comm]
  rw [List.map_congr_left h,rat_sum_map_scale,Rat.mul_comm]

end BHPT.AtomPrep.PinSample
