module
public import BHPT.AtomDecompSbudget
public import BHPT.AtomPredecessorLedger
public import BHPT.SurvivalPrediction
public import BHPT.NibbleLinearDrift
public import BHPT.PinProtected

@[expose] public section

/-! Signed prices on the actual multiplicity ledger. The coefficient
can depend on both the sparse queried site and the paying ordinary
job. No positivity or factorization is required of that coefficient. -/
namespace BHPT.AtomPrep.Tariff
open Nibble Coins
variable {α β : Type}

theorem signed_sum (L : List α) (w : α→Nat) (f : α→Rat) (C : Rat)
    (lim : ∀ a∈L,Box (f a) ((w a:Rat)*C)) :
    Box (L.map f).sum (((L.map w).sum:Rat)*C) := by
  rw [PinColor.cast_sum_nat,List.map_map,Rat.mul_comm,←rat_sum_map_scale]
  apply sum_box
  intro a ma
  change Box _ (C*(w a:Rat))
  rw [Rat.mul_comm]
  exact lim a ma

theorem enlarge_sum {n m : Nat} {C s : Rat} (h : Box s ((n:Rat)*C))
    (c : 0≤C) (p : n≤m) : Box s ((m:Rat)*C) :=
  h.enlarge (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr p) c)

theorem signed_flat (J : List α) (r : α→List β) (f : β→Rat) :
    ((J.flatMap r).map f).sum=(J.map fun a => ((r a).map f).sum).sum := by
  induction J with
  | nil => rfl
  | cons h J ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

def tagged (J : List α) (r : α→List β) (f : α→β→Rat) :=
  J.flatMap (fun a => (r a).map (fun x => (f a x,x)))

variable [DecidableEq β]

def signed (J : List α) (r : α→List β) (f : α→β→Rat) :=
  ancestorCharge (tagged J r f) id

theorem signed_at (J : List α) (r : α→List β) (f : α→β→Rat) (x : β) :
    signed J r f x =
      (J.map fun a => ((r a).map fun y => if decide (x=y) then f a y else 0).sum).sum := by
  rw [signed,ancestorCharge,tagged,signed_flat]
  simp only [List.map_map]
  rfl

theorem signed_diag (J : List α) (r : α→List β) (f k : α→β→Rat)
    (x : β) (h : ∀ a∈J,f a x=k a x) : signed J r f x=signed J r k x := by
  rw [signed_at,signed_at]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  by_cases q : x=y
  · subst y; rw [h a m]
  · simp [q]

theorem signed_receipt (U : List β) (d : U.Nodup)
    (J : List α) (r : α→List β) (f : α→β→Rat) (sub : ∀ a∈J,r a⊆U)
    (hit : β→Bool) :
    (U.map fun x => if hit x then signed J r f x else 0).sum =
      (J.map fun a => ((r a).map fun y => if hit y then f a y else 0).sum).sum := by
  have ok : ∀ t∈tagged J r f,t.2∈U := by
    intro t m
    obtain ⟨a,n,l⟩ := List.mem_flatMap.mp m
    obtain ⟨y,b,rfl⟩ := List.mem_map.mp l
    exact sub a n b
  unfold signed
  rw [←grouped_predecessor_tickets _ d _ ok id hit,ticketWeight,tagged,signed_flat]
  simp only [List.map_map]
  rfl

theorem signed_box (J : List α) (r : α→List β) (f : α→β→Rat) (w : α→Nat) (C : Rat)
    (lim : ∀ a∈J,∀ y∈r a,Box (f a y) ((w a:Rat)*C)) (x : β) :
    Box (signed J r f x) ((issue J w r x:Rat)*C) := by
  rw [signed_at,issue]
  apply signed_sum
  intro a ma
  change Box (((r a).map fun y => if decide (x=y) then f a y else 0).sum)
    (((w a*(r a).countP (fun y => decide (y=x)):Nat):Rat)*C)
  rw [←sum_filter_as_ite,List.countP_eq_length_filter,
    show (fun y => decide (x=y))=(fun y => decide (y=x)) from funext (fun y => by simp [eq_comm]),
    ←DegreeLedger.sum_map_const]
  exact signed_sum _ _ _ _ (fun y m => lim a ma y (List.mem_filter.mp m).1)

end BHPT.AtomPrep.Tariff
