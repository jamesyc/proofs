module
public import BHPT.PathCaseBForecast

@[expose] public section

namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble
variable {v g : Nat}

private theorem prod_repeat (f : Unit→Rat) (m : Nat) :
    ((List.replicate m ()).map f).prod=(f ())^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ,List.map_cons,List.prod_cons,ih,Rat.pow_succ,Rat.mul_comm]

private theorem unitPow (m : Nat) (p p' ε : Rat)
    (p0 : 0≤p ∧ p≤1) (p1 : 0≤p' ∧ p'≤1) (gap : Box (p-p') ε) :
    (0≤p^m ∧ p^m≤1) ∧ (0≤p'^m ∧ p'^m≤1) ∧ Box (p^m-p'^m) ((m:Rat)*ε) := by
  have h := unit_product_drift (List.replicate m ()) (fun _ => p) (fun _ => p') ε
    (fun _ _ => p0) (fun _ _ => p1) (fun _ _ => gap)
  simpa only [prod_repeat,List.length_replicate] using h

private theorem unit_weight (p : Rat) (h : 0≤p ∧ p≤1) (b : Bool) :
    0≤prescribedWeight p (some b) ∧ prescribedWeight p (some b)≤1 := by
  cases b <;> simp only [prescribedWeight] <;> grind

private theorem unit_weight_tilt (p p' e : Rat) (h : Box (p-p') e) (b : Bool) :
    Box (prescribedWeight p (some b)-prescribedWeight p' (some b)) e := by
  cases b
  · simp only [prescribedWeight]
    have eq : (1-p)-(1-p')=-(p-p') := by grind
    exact eq ▸ h.neg
  · exact h

namespace RawStar
variable (S : RawStar v g)

/-- Replace the tilted draw rates by the target probabilities, and
bill the quantifiably missing fixed centers. All colors remain on the
same original tape; no joint read is inferred from marginals. -/
theorem tilt_to_nominal (p p' : Rat) (s s' : Fin g→Rat) (e : Rat)
    (v0 : 0<v) (p0 : 0≤p ∧ p≤1) (p1 : 0≤p' ∧ p'≤1)
    (s0 : ∀ i,0≤s i ∧ s i≤1) (s1 : ∀ i,0≤s' i ∧ s' i≤1)
    (pGap : Box (p-p') e) (sGap : ∀ i,Box (s i-s' i) e) :
    Box (S.forecast p s-p'^S.centers.length*
      (S.flags.map fun a => prescribedWeight (s' a.1) (some a.2)).prod)
      (((S.centers.length+S.flags.length:Nat):Rat)*e+(S.centers.length:Rat)*(v:Rat)⁻¹) := by
  let a := p^S.centers.length
  let a' := p'^S.centers.length
  let w := (S.flags.map fun x => prescribedWeight (s x.1) (some x.2)).prod
  let w' := (S.flags.map fun x => prescribedWeight (s' x.1) (some x.2)).prod
  let t := (S.targets.length:Rat)*(v:Rat)⁻¹
  obtain ⟨ab,ab',ad⟩ := unitPow S.centers.length p p' e p0 p1 pGap
  obtain ⟨wb,wb',wd⟩ := unit_product_drift S.flags
    (fun x => prescribedWeight (s x.1) (some x.2))
    (fun x => prescribedWeight (s' x.1) (some x.2)) e
    (fun x _ => unit_weight (s x.1) (s0 x.1) x.2)
    (fun x _ => unit_weight (s' x.1) (s1 x.1) x.2)
    (fun x _ => unit_weight_tilt (s x.1) (s' x.1) e (sGap x.1) x.2)
  have az : Box a 1 := ⟨by change _≤a; exact Rat.le_trans (by decide : (-1:Rat)≤0) ab.1,ab.2⟩
  have wz : Box w' 1 := ⟨Rat.le_trans (by decide : (-1:Rat)≤0) wb'.1,wb'.2⟩
  have e1 : Box (a*w-a'*w') (((S.centers.length+S.flags.length:Nat):Rat)*e) := by
    have h := (az.mul wd).add (ad.mul wz)
    simp only [Rat.one_mul,Rat.mul_one] at h
    change Box (a*(w-w')+(a-a')*w') _ at h
    have eq : a*(w-w')+(a-a')*w'=a*w-a'*w' := by
      simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.neg_mul,Rat.mul_neg]
      grind
    rw [eq] at h
    rw [Rat.natCast_add,Rat.add_mul,Rat.add_comm]
    exact h
  have N0 := Rat.natCast_pos.mpr v0
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  have card : S.centers.length+S.targets.length=v := by
    have h := Hall.length_without (List.nodup_finRange v) S.distinct
      (show S.centers⊆List.finRange v from fun _ _ => List.mem_finRange _)
    exact h.trans List.length_finRange
  have cardR : (S.centers.length:Rat)+(S.targets.length:Rat)=(v:Rat) := by
    exact_mod_cast card
  have c := congrArg (fun q : Rat => q*(v:Rat)⁻¹) cardR
  rw [Rat.add_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt N0)] at c
  have et : t-1= -((S.centers.length:Rat)*(v:Rat)⁻¹) := by dsimp [t]; grind
  have tbox : Box (t-1) ((S.centers.length:Rat)*(v:Rat)⁻¹) := by
    rw [et]
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=S.centers.length)) inv0
    exact ⟨Rat.le_refl,by grind⟩
  have w0 : Box w 1 := ⟨Rat.le_trans (by decide : (-1:Rat)≤0) wb.1,wb.2⟩
  have e2 := e1.add (tbox.mul (az.mul w0))
  simp only [Rat.mul_one] at e2
  change Box (t*(a*w)-a'*w') _
  have equiv : a*w-a'*w'+(t-1)*(a*w)=t*(a*w)-a'*w' := by
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.one_mul,Rat.neg_mul]
    grind
  rwa [equiv] at e2

end RawStar
end BHPT.PathCase
