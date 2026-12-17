module
public import BHPT.PathCaseP3MarkCharges

@[expose] public section

namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g : Nat}

theorem native_width_total (T : List (RangedRead (NativePort v g))) :
    ((coordinates v g).map (nativeWidth T)).sum=rangeTotal (allNativePorts v g) T := by
  let f := nativeWidth T
  change ((coordinates v g).map f).sum=_
  unfold coordinates
  rw [List.map_append,List.sum_append,←rat_sum_perm keep_inventory f,List.map_map,List.map_map]
  have h : (f ∘ Sum.inr : Fin g×Fin v→Rat)=(fun _=>0) := rfl
  have j : (f ∘ embed)=(addressWidth T) := by
    funext a
    change addressWidth T (fromRaw (literalPort a))=addressWidth T a
    rw [back_literal]
  rw [h,rat_sum_const,Rat.mul_zero,Rat.add_zero,j,exact_width_double_count]

theorem mixed_p3_budget {ι : Type} (I : List ι) (nd : I.Nodup)
    (R : ι→RangedRead (NativePort v g)) (W : ι→List (RawAddress v g×Bool))
    (zero : ∀ i ω,Box ((R i).eval ω) (R i).width)
    (cap D T : Rat) (cap0 : 0≤cap) (D0 : 0≤D)
    (term : ∀ i∈I,(R i).width≤cap)
    (native : ∀ a,nativeWidth (I.map R) a≤D) (total : rangeTotal (allNativePorts v g) (I.map R)≤T)
    (k : Nat) (few : ∀ i∈I,(W i).length≤k)
    (once : ∀ a,∀ i∈I,∀ j∈I,a∈markAddresses (W i)→a∈markAddresses (W j)→i=j)
    (p : Address v g→Rat) (p1 : ∀ a∈coordinates v g,p a≤1) :
    let M := I.map fun i=>markRead (R i) (W i) (zero i)
    (∀ a∈coordinates v g,HasWidth (scoreOf M) a (addressWidth M a) ∧ addressWidth M a≤D+cap) ∧
    ((coordinates v g).map fun a=>p a*addressWidth M a*addressWidth M a).sum≤
      (D+cap)*(T+(I.length:Rat)*((2*k:Nat):Rat)*cap) := by
  intro M
  have point a := mark_point_budget I nd R W zero a cap D cap0 term (native a) (once a)
  refine ⟨fun a _=>⟨read_score_spread M a,point a⟩,?_⟩
  apply Rat.le_trans (raw_read_squared_credit _ p M (D+cap) p1 (fun a _=>point a))
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.add_nonneg D0 cap0)
  have h := mark_total_budget I (coordinates v g) distinct R W zero cap cap0 term k few
  rw [native_width_total] at h
  exact Rat.le_trans h (rat_add_le total Rat.le_refl)

end BHPT.PathCase.RawThin
