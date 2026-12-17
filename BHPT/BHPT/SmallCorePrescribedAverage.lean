module
public import BHPT.PinProtected
public import BHPT.SmallCorePrescribedObstruction
public import BHPT.SmallCoreFractionalFactor
public import BHPT.InfluenceCauchy
public import BHPT.SmallCoreGreedyUpper

@[expose] public section

/-! Average both endpoint degrees on the actual overflow copy list.
Reuse the library's finite Cauchy and weighted-fiber theorem. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed
open Coins Nibble

variable {b p : Nat} {G : BipartiteCopies b b p} {L : Fin b→Fin b→Prop}
variable {C : Paint G L} {want : Fin b→Nat}

private theorem cast_mass (A : List α) (f : α→Nat) :
    (mass A f:Rat)=(A.map fun x => (f x:Rat)).sum := by
  unfold mass
  rw [AtomPrep.PinColor.cast_sum_nat,List.map_map]
  rfl

private theorem bucket_average {r : Nat} (E : List α) (key : α→Fin r) :
    (E.length:Rat)*(E.length:Rat)≤(r:Rat)*
      (E.map fun e => ((bucket E key (key e)).length:Rat)).sum := by
  let d x := (bucket E key x).length
  let V := List.finRange r
  have total : mass V d=E.length := by
    change mass V (fun x => (bucket E key x).length)=E.length
    rw [mass_bucket _ (List.nodup_finRange _)]
    rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _))]
  have weights : mass V (fun x => d x * d x)=mass E (d ∘ key) := by
    have t := mass_weighted_bucket V (List.nodup_finRange _) E key (d ∘ key)
    rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _))] at t
    have step : (fun x => mass (bucket E key x) (d ∘ key))=fun x => d x*d x := by
      funext x
      have eq : mass (bucket E key x) (d ∘ key)=mass (bucket E key x) (fun _ => d x) := by
        unfold mass
        congr 1
        apply List.map_congr_left
        intro e he
        have k := of_decide_eq_true (List.mem_filter.mp he).2
        change d (key e)=d x
        rw [k]
      rw [eq,mass_const]
    rwa [step] at t
  have cauchy := Nibble.rat_cauchy V (fun x => (d x:Rat))
  have sumEq : (V.map (fun x => (d x:Rat))).sum=(E.length:Rat) := by rw [←cast_mass,total]
  have sqEq : (V.map (fun x => (d x:Rat)*(d x:Rat))).sum=
      (E.map (fun e => (d (key e):Rat))).sum := by
    simp only [← Rat.natCast_mul]
    rw [←cast_mass,←cast_mass]
    exact congrArg (fun k : Nat => (k:Rat)) weights
  rw [sumEq,sqEq] at cauchy
  simpa [V,d] using cauchy

namespace ClosedDeficit
variable (S : ClosedDeficit C want)

theorem endpoint_average (D F : Nat)
    (dleft : ∀ x,G.leftDegree x≤D) (dright : ∀ y,G.rightDegree y≤D)
    (forbid : ∀ x,(forbiddenColors L x).length≤F)
    (positive : 0<(load (C:=C) S.A).length) :
    2*(load (C:=C) S.A).length+b*S.B.length≤b*(2*D+F) := by
  let E := load (C:=C) S.A
  let m := (E.length:Rat)
  let dl := fun e : Fin p => (S.leftA (G.left e):Rat)
  let dr := fun e : Fin p => (S.rightA (G.right e):Rat)
  have l := bucket_average E G.left
  have r := bucket_average E G.right
  change m*m≤(b:Rat)*(E.map dl).sum at l
  change m*m≤(b:Rat)*(E.map dr).sum at r
  have single (e : Fin p) (em : e∈E) :
      (S.B.length:Rat)+dl e+dr e≤2*(D:Rat)+(F:Rat) := by
    have a := Rat.natCast_le_natCast.mpr (S.endpoint_pressure em D F dleft dright (forbid (G.left e)))
    push_cast at a
    exact a
  have cap := rat_sum_map_le E _ _ single
  rw [rat_sum_map_add E (fun x => (S.B.length:Rat)+dl x) dr,
      rat_sum_map_add E (fun _ => (S.B.length:Rat)) dl,rat_sum_const,rat_sum_const] at cap
  change m*(S.B.length:Rat)+(E.map dl).sum+(E.map dr).sum≤m*(2*(D:Rat)+(F:Rat)) at cap
  have bc := Rat.mul_le_mul_of_nonneg_left cap (Rat.natCast_nonneg (a:=b))
  have a : m*(2*m+(b:Rat)*(S.B.length:Rat))≤m*((b:Rat)*(2*(D:Rat)+(F:Rat))) := by
    grind
  have result := Rat.le_of_mul_le_mul_left a (Rat.natCast_pos.mpr positive)
  apply Rat.natCast_le_natCast.mp
  push_cast
  exact result

theorem there_is_overflow (total : mass (List.finRange b) want=p) :
    ∃ i∈S.A,want i<C.count i := by
  obtain ⟨j,_,under⟩ := S.under
  apply Classical.byContradiction
  intro no
  have all (i : Fin b) : C.count i≤want i :=
    Nat.le_of_not_gt (fun h => no ⟨i,S.overIn i h,h⟩)
  have le (i : Fin b) : C.count i+(if i∈[j] then 1 else 0)≤want i := by
    by_cases eq : i=j
    · subst i; simp; omega
    · simp [eq,all i]
  have z := DegreeLedger.sum_map_le (List.finRange b)
    (fun i => C.count i+(if i∈[j] then 1 else 0)) want (fun i _ => le i)
  change mass (List.finRange b) (fun i => C.count i+(if i∈[j] then 1 else 0))≤
    mass (List.finRange b) want at z
  rw [mass_add,RegularGreedy.indicator_mass [j] (by simp),C.total,total] at z
  simp at z
  omega

theorem load_pos (total : mass (List.finRange b) want=p) :
    0<(load (C:=C) S.A).length := by
  obtain ⟨i,am,over⟩ := S.there_is_overflow total
  have pos : 0<(C.fiber i).length := Nat.lt_of_le_of_lt (Nat.zero_le _) over
  obtain ⟨e,ef⟩ := List.exists_mem_of_length_pos pos
  exact List.length_pos_of_mem (mem_load.mpr (C.fiber_mem.mp ef ▸ am))

theorem lower_count (k : Rat) (bound : ∀ i,k≤(want i:Rat)) :
    (S.A.length:Rat)*k≤((load (C:=C) S.A).length:Rat) := by
  have h := rat_sum_map_le S.A (fun _ => k) (fun i => (C.count i:Rat))
    (fun i im => Rat.le_trans (bound i) (Rat.natCast_le_natCast.mpr (S.notUnder i im)))
  rw [rat_sum_const,←cast_mass,←load_sum S.A S.leftND] at h
  exact h

end ClosedDeficit
end BHPT.SmallCore.BipartiteCopies.Prescribed
