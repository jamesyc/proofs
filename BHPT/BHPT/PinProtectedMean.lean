module
public import BHPT.PinProtected
public import BHPT.CoinDisjointReads

@[expose] public section

namespace BHPT.AtomPrep.PinColor
open Coins
variable {l r : Nat}

def inflation (s bonus : Rat) : Rat := (1+bonus)/(s*s)

theorem protection_room (δ ρ ζ : Rat) (δ0 : 0≤δ) (δ1 : δ≤1)
    (ρ0 : 0≤ρ) (ρδ : 8*ρ≤δ) (ζδ : 8*ζ≤δ) :
    inflation (1-ρ) ζ*(1-δ)≤1 := by
  have s0 : 0<1-ρ := by grind
  have square := Rat.mul_pos s0 s0
  let t := δ/8
  have ct : t*8=δ := Rat.div_mul_cancel (by decide)
  have t0 : 0≤t := Rat.mul_nonneg δ0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  have q := Rat.mul_nonneg ρ0 ρ0
  have d := Rat.mul_nonneg t0 δ0
  have k := Rat.mul_le_mul_of_nonneg_right (by grind : 1+ζ≤1+t) (by grind : 0≤1-δ)
  have a : (1+t)*(1-δ)≤(1-ρ)*(1-ρ) := by grind
  apply Rat.le_of_mul_le_mul_right _ square
  have changeIt : inflation (1-ρ) ζ*(1-δ)*((1-ρ)*(1-ρ))=(1+ζ)*(1-δ) := by
    unfold inflation
    rw [Rat.mul_comm ((1+ζ)/((1-ρ)*(1-ρ))) (1-δ),Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt square),Rat.mul_comm]
  rw [Rat.one_mul,changeIt]
  exact Rat.le_trans k a

def copyFrequency (k : Nat) (w : Rat) : Rat := (copiesAt k w:Rat)/(k:Rat)

theorem frequency_bounds (k : Nat) (k0 : 0<k) (w : Rat) (w0 : 0≤w) :
    copyFrequency k w≤w ∧ w<copyFrequency k w+(1:Rat)/(k:Rat) := by
  have k' := Rat.natCast_pos.mpr k0
  have c := Rat.div_mul_cancel (a := (copiesAt k w:Rat)) (Rat.ne_of_gt k')
  have one := Rat.div_mul_cancel (a := (1:Rat)) (Rat.ne_of_gt k')
  have a := copy_floor_lower (k := k) w0
  have b := copy_floor_upper (k := k) w0
  constructor
  · apply Rat.le_of_mul_le_mul_right _ k'
    rw [copyFrequency,c,Rat.mul_comm w]
    exact a
  · apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt k')
    rw [copyFrequency,Rat.add_mul,c,one,Rat.mul_comm w]
    exact b

theorem protected_entry_law (U : List (Port l r)) (nd : U.Nodup) (e : Line l r)
    (hl : left e∈U) (hr : right e∈U) (s x : Rat) (k : Nat) :
    expectation (fun _ => s) U
      (fun keep => copyFrequency k (if keep (left e) && keep (right e) then x else 0))=
      (s*s)*copyFrequency k x := by
  have neq : left e≠right e := Sum.inl_ne_inr
  let T : List (Port l r×Bool) := [(left e,true),(right e,true)]
  have a := joint_event (fun _ => s) U T nd (by simp [T,neq]) (fun u hu => by
    simp only [T,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun x => x.symm ▸ hl) (fun x => x.symm ▸ hr))
  have eq : (fun keep => indicator (takes T keep))=
      fun keep => indicator (keep (left e) && keep (right e)) := by
    funext keep
    unfold T takes
    cases h : keep (left e) <;> cases g : keep (right e) <;> simp [h,g,validBit]
  have zero : copyFrequency k 0=0 := by
    simp only [copyFrequency,copiesAt,Rat.mul_zero,Rat.div_def]
    have fl : (0:Rat).floor=0 := Rat.floor_intCast 0
    rw [fl]
    change (0:Rat)*(k:Rat)⁻¹=0
    exact Rat.zero_mul _
  have form : (fun (keep : Port l r→Bool) => copyFrequency k (if keep (left e) && keep (right e) then x else 0))=
      fun keep => copyFrequency k x*indicator (keep (left e) && keep (right e)) := by
    funext keep
    cases g : keep (left e) && keep (right e) <;>
      simp [indicator,zero]
  rw [form,exp_scale,←eq,a]
  simp only [T,List.map_cons,List.map_nil,prescribedWeight,List.prod_cons,List.prod_nil,Rat.mul_one]
  exact Rat.mul_comm ..

/-- Unconditional initial dyadic intensity before the local merges.
The error is one absolute dyadic unit. Distinct port addresses are
proved from their sum tags, not assumed independent when shared. -/
theorem protected_intensity (U : List (Port l r)) (nd : U.Nodup) (e : Line l r)
    (hl : left e∈U) (hr : right e∈U) (k : Nat) (k0 : 0<k) (s bonus base : Rat)
    (s0 : 0<s) (s1 : s≤1) (b0 : 0≤1+bonus) (x0 : 0≤base) :
    let x := inflation s bonus*base
    let expected := expectation (fun _ => s) U
      (fun keep => copyFrequency k (if keep (left e) && keep (right e) then x else 0))
    expected≤(1+bonus)*base ∧ (1+bonus)*base<expected+(1:Rat)/(k:Rat) := by
  let x := inflation s bonus*base
  have d0 := Rat.mul_pos s0 s0
  have xx : 0≤x := Rat.mul_nonneg (Rat.mul_nonneg b0 (Rat.le_of_lt (Rat.inv_pos.mpr d0))) x0
  change _≤_ ∧ _<_+_
  rw [protected_entry_law U nd e hl hr s x k]
  have f := frequency_bounds k k0 x xx
  have same : s*s*x=(1+bonus)*base := by
    have q := Rat.div_mul_cancel (a := 1+bonus) (Rat.ne_of_gt d0)
    simp only [x,inflation]
    grind
  have a := Rat.mul_le_mul_of_nonneg_left f.1 (Rat.le_of_lt d0)
  have b := Rat.mul_lt_mul_of_pos_left f.2 d0
  have d1 : s*s≤1 := by
    have h := Rat.mul_le_mul_of_nonneg_left s1 (Rat.le_of_lt s0)
    rw [Rat.mul_one] at h
    exact Rat.le_trans h s1
  have r0 : 0≤(1:Rat)/(k:Rat) :=
    Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr k0)))
  have c := Rat.mul_le_mul_of_nonneg_right d1 r0
  rw [same,Rat.mul_add] at b
  rw [Rat.one_mul] at c
  exact ⟨by rwa [same] at a,by grind⟩

end BHPT.AtomPrep.PinColor
