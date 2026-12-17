module
public import BHPT.PinProtectedMean

@[expose] public section

/-! The left shore is a physical edge and right is a guest slot.
One line has exactly one endpoint of each kind, so the global
inflation constant is the inverse product of the two keep rates. -/
namespace BHPT.AtomPrep.PinColor
open Coins
variable {l r : Nat}

def shoreKeep (p q : Rat) : Port l r→Rat := Sum.elim (fun _ => p) (fun _ => q)

def inflationPair (p q bonus : Rat) : Rat := (1+bonus)/(p*q)

theorem shore_keep_left (p q : Rat) (e : Line l r) : shoreKeep p q (left e)=p := rfl

theorem shore_keep_right (p q : Rat) (e : Line l r) : shoreKeep p q (right e)=q := rfl

theorem shore_keep_bounds (p q : Rat) (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) :
    ∀ u : Port l r,0≤shoreKeep p q u ∧ shoreKeep p q u≤1 := by
  rintro (x|y)
  · exact ⟨p0,p1⟩
  · exact ⟨q0,q1⟩

theorem pair_protection_room (δ ρE ρS ζ : Rat) (δ0 : 0≤δ) (δ1 : δ≤1)
    (p0 : 0≤ρE) (pδ : 8*ρE≤δ) (q0 : 0≤ρS) (qδ : 8*ρS≤δ)
    (_ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ) :
    inflationPair (1-ρE) (1-ρS) ζ*(1-δ)≤1 := by
  let t := δ/8
  have te := Rat.div_mul_cancel (a:=δ) (by decide : (8:Rat)≠0)
  have tz : 0≤t := Rat.mul_nonneg δ0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  have ap : 0<1-ρE := by grind
  have aq : 0<1-ρS := by grind
  have den0 := Rat.mul_pos ap aq
  have k := Rat.mul_le_mul_of_nonneg_right (by grind : 1+ζ≤1+t) (by grind : 0≤1-δ)
  have a : (1+t)*(1-δ)≤(1-ρE)*(1-ρS) := by
    have eq : δ=8*t := by change δ=8*(δ/8); grind
    have d := Rat.mul_nonneg δ0 tz
    have z := Rat.mul_nonneg p0 q0
    grind
  apply Rat.le_of_mul_le_mul_right _ den0
  rw [Rat.one_mul]
  have v : inflationPair (1-ρE) (1-ρS) ζ*(1-δ)*((1-ρE)*(1-ρS))=(1+ζ)*(1-δ) := by
    unfold inflationPair
    rw [Rat.mul_comm ((1+ζ)/((1-ρE)*(1-ρS))) (1-δ),Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt den0),Rat.mul_comm]
  rw [v]
  exact Rat.le_trans k a

theorem protected_entry_law_shore (U : List (Port l r)) (nd : U.Nodup) (e : Line l r)
    (hl : left e∈U) (hr : right e∈U) (p q x : Rat) (k : Nat) :
    expectation (shoreKeep p q) U
      (fun keep => copyFrequency k (if keep (left e) && keep (right e) then x else 0))=
      (p*q)*copyFrequency k x := by
  have neq : left e≠right e := Sum.inl_ne_inr
  let T : List (Port l r×Bool) := [(left e,true),(right e,true)]
  have a := joint_event (shoreKeep p q) U T nd (by simp [T,neq]) (fun u hu => by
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
  simp only [T,List.map_cons,List.map_nil,prescribedWeight,List.prod_cons,List.prod_nil,Rat.mul_one,
    shore_keep_left,shore_keep_right]
  exact Rat.mul_comm ..

theorem protected_intensity_shore (U : List (Port l r)) (nd : U.Nodup) (e : Line l r)
    (hl : left e∈U) (hr : right e∈U) (k : Nat) (k0 : 0<k) (p q bonus base : Rat)
    (p0 : 0<p) (p1 : p≤1) (q0 : 0<q) (q1 : q≤1) (b0 : 0≤1+bonus) (x0 : 0≤base) :
    let x := inflationPair p q bonus*base
    let expected := expectation (shoreKeep p q) U
      (fun keep => copyFrequency k (if keep (left e) && keep (right e) then x else 0))
    expected≤(1+bonus)*base ∧ (1+bonus)*base<expected+(1:Rat)/(k:Rat) := by
  let x := inflationPair p q bonus*base
  have d0 := Rat.mul_pos p0 q0
  have xx : 0≤x := Rat.mul_nonneg (Rat.mul_nonneg b0 (Rat.le_of_lt (Rat.inv_pos.mpr d0))) x0
  change _≤_ ∧ _<_+_
  rw [protected_entry_law_shore U nd e hl hr p q x k]
  have f := frequency_bounds k k0 x xx
  have same : p*q*x=(1+bonus)*base := by
    have h := Rat.div_mul_cancel (a := 1+bonus) (Rat.ne_of_gt d0)
    simp only [x,inflationPair]
    grind
  have a := Rat.mul_le_mul_of_nonneg_left f.1 (Rat.le_of_lt d0)
  have b := Rat.mul_lt_mul_of_pos_left f.2 d0
  have d1 : p*q≤1 := by
    have h := Rat.mul_le_mul_of_nonneg_left q1 (Rat.le_of_lt p0)
    rw [Rat.mul_one] at h
    exact Rat.le_trans h p1
  have r0 : 0≤(1:Rat)/(k:Rat) :=
    Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr k0)))
  have c := Rat.mul_le_mul_of_nonneg_right d1 r0
  rw [same,Rat.mul_add] at b
  rw [Rat.one_mul] at c
  exact ⟨by rwa [same] at a,by grind⟩

end BHPT.AtomPrep.PinColor
