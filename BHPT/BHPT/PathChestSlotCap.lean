module
public import BHPT.PathChestPressureSlots

@[expose] public section

/-! A genuine fixed-graph slot bound, uniform in all seven-word
choices. Only the number of requests of this guest and the number
of its original endpoints adjacent to a free host label enter it. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BulkPattern
variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

def jobsAt (s : Fin m) := (List.finRange t).filter fun i => (E.origin i).1==s

noncomputable def guestHits (s : Fin m) (x : Fin (hostOrder b)) :=
  ((jobsAt E s).map fun a => endsTouch (originPiece E a) x).sum

def slotCost (w d l h jobs hits : Rat) :=
  (lockPrice w d h l 1 0*4)*jobs + lockPrice w d h l 1 1*hits

variable {w d l h : Rat} (bands : ∀ a,PoolWindow (originPiece E a) w d l h)

private theorem slot_sum_bound (a : Fin t) (x : Fin (hostOrder b))
    (H : PoolWindow (originPiece E a) w d l h) :
    ((List.finRange 6).map fun (i : Fin 6) => E.roster.role (six_free E) a i x).sum ≤
      if E.free (E.origin a).1 x then lockPrice w d h l 1 0 * 4 +
        lockPrice w d h l 1 1 * endsTouch (originPiece E a) x else 0 := by
  have p := rat_sum_map_le (List.finRange 6)
    (fun i => lockMass (originPiece E a) (slotLock i x))
    (fun i => toll (originPiece E a) i x (lockPrice w d h l 1 0) (lockPrice w d h l 1 1))
    (fun i _ => slot_price_band _ i x H)
  rw [six_slot_tolls] at p
  have eq : (fun i : Fin 6 => E.roster.role (six_free E) a i x) =
      (fun i => lockMass (originPiece E a) (slotLock i x)) := funext fun i => slot_role_exact E a i x
  rw [eq]
  exact p

include bands in
theorem slot_measured (s : Fin m) (x : Fin (hostOrder b)) :
    E.roster.slotPrice (six_free E) s x ≤
      if E.free s x then slotCost w d l h ((jobsAt E s).length:Rat) (guestHits E s x)
      else 0 := by
  let p := lockPrice w d h l 1 0
  let q := lockPrice w d h l 1 1
  let cost (a : Fin t) := p*4 + q*endsTouch (originPiece E a) x
  have expanded : slotCost w d l h ((jobsAt E s).length:Rat) (guestHits E s x) =
      ((jobsAt E s).map cost).sum := by
    unfold cost slotCost guestHits
    rw [rat_sum_map_add,rat_sum_const,rat_sum_map_scale,Rat.mul_comm _ ((jobsAt E s).length:Rat)]
  let payable (a : Fin t) := if (E.origin a).1=s ∧ E.free s x=true then cost a else 0
  have total :
      (if E.free s x then slotCost w d l h ((jobsAt E s).length:Rat) (guestHits E s x)
      else 0) = ((List.finRange t).map payable).sum := by
    rw [expanded,jobsAt,sum_filter_as_ite]
    cases f : E.free s x <;> simp [payable,f,rat_sum_const,Rat.mul_zero]
  rw [total,PieceRoster.slotPrice]
  apply rat_sum_map_le
  intro a _
  have job := slot_sum_bound E a x (bands a)
  change ((List.finRange 6).map fun (i : Fin 6) =>
    if (E.origin a).1=s then E.roster.role (six_free E) a i x else 0).sum ≤ payable a
  by_cases k : (E.origin a).1=s
  · simp only [payable,k,ite_true,true_and]
    rw [k] at job
    exact job
  · simp only [payable,k,ite_false,false_and,rat_sum_const,Rat.mul_zero,Rat.le_refl]

theorem slot_cost_mono (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h)
    {j a J A : Rat} (jobs : j≤J) (ends : a≤A) :
    slotCost w d l h j a ≤ slotCost w d l h J A := by
  have u := Rat.mul_le_mul_of_nonneg_left jobs (Rat.mul_nonneg
    (Rat.le_of_lt (lock_price_pos w0 d0 h0 l0 1 0)) (by decide : (0:Rat)≤4))
  have v := Rat.mul_le_mul_of_nonneg_left ends (Rat.le_of_lt (lock_price_pos w0 d0 h0 l0 1 1))
  unfold slotCost
  grind only

structure SlotInventory (J A : Rat) : Prop where
  jobs : ∀ s,((jobsAt E s).length:Rat)≤J
  neighbors : ∀ s x,E.free s x=true → guestHits E s x≤A

theorem slot_inventory_reuse {J : EBook I G t} {jobs hits : Rat}
    (origin : J.origin=E.origin) (free : J.free=E.free) (s : SlotInventory E jobs hits) :
    SlotInventory J jobs hits := by
  cases E; cases J
  dsimp only at origin free
  subst_vars
  exact ⟨s.jobs,s.neighbors⟩

theorem slot_price_cap {q : Option Bool → CountWindow}
    (H : PressureInput E w d l h q) {τ jobs hits : Rat} (hi : τ≤1)
    (info : SlotInventory E jobs hits) (cap : slotCost w d l h jobs hits≤1-τ) :
    ∀ s x,E.roster.slotPrice (six_free E) s x≤1-τ := by
  intro s x
  apply Rat.le_trans (slot_measured E H.pools s x)
  split
  · rename_i f
    exact Rat.le_trans (slot_cost_mono H.w0 H.d0 H.l0 H.h0
      (info.jobs s) (info.neighbors s x f)) cap
  · grind only

end BHPT.PathCase.StageG
