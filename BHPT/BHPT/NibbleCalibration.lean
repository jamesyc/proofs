module
public import BHPT.NibbleSurvival

@[expose] public section

namespace BHPT.Nibble

open Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem avoid_bounds {α : Type} (L : List α) (p : α→Rat) (valid : ∀ a∈L, 0≤p a ∧ p a≤1) :
    0≤(L.map fun e => 1-p e).prod ∧
    1-(L.map p).sum ≤(L.map fun e => 1-p e).prod ∧
    (L.map fun e => 1-p e).prod≤1 := by
  induction L with
  | nil =>
    change 0≤(1:Rat) ∧ 1-0≤1 ∧ 1≤1
    exact ⟨by decide,by grind,Rat.le_refl⟩
  | cons a L ih =>
    have q := valid a (by simp)
    obtain ⟨n,l,u⟩ := ih (fun e he => valid e (List.mem_cons_of_mem a he))
    let w := (L.map fun e => 1-p e).prod
    let r := (L.map p).sum
    have r0 (M : List α) (vm : ∀ e∈M, 0≤p e) : 0≤(M.map p).sum := by
      induction M with
      | nil => exact Rat.le_refl
      | cons z M iM => exact Rat.add_nonneg (vm z (by simp)) (iM (fun e he => vm e (by simp [he])))
    have dl : 0≤(1-p a) := by grind
    have lh : 0 ≤ p a * r := Rat.mul_nonneg q.1 (r0 L (fun e he => (valid e (List.mem_cons_of_mem a he)).1))
    have t := Rat.mul_le_mul_of_nonneg_left l dl
    have s := Rat.mul_le_mul_of_nonneg_left u dl
    change 0≤(1-p a)*w ∧ 1-(p a+r)≤(1-p a)*w ∧ (1-p a)*w≤1
    exact ⟨Rat.mul_nonneg dl n,by grind,by grind⟩

def noMark (S : State G) (mark : Fin m→Rat) (x : Fin v) : Rat :=
  ((markedPositions S [x]).map fun e => 1-mark e).prod

def dropBias (S : State G) (mark : Fin m→Rat) (s : Rat) (x : Fin v) : Rat :=
  1-s/noMark S mark x

def roundLaw (S : State G) (mark : Fin m→Rat) (s : Rat) : Address v m→Rat
  | .inl e => mark e
  | .inr x => dropBias S mark s x

theorem drop_legal (S : State G) (mark : Fin m→Rat) (s : Rat) (x : Fin v) (s0 : 0<s)
    (lower : s≤noMark S mark x) : 0≤dropBias S mark s x ∧ dropBias S mark s x≤1 := by
  have mark0 : 0<noMark S mark x := by grind
  have bound : 0≤s/noMark S mark x := Rat.mul_nonneg (Rat.le_of_lt s0)
    (Rat.le_of_lt (Rat.inv_pos.mpr mark0))
  have mul : (s/noMark S mark x)*noMark S mark x=s := Rat.div_mul_cancel (Rat.ne_of_gt mark0)
  have upper : s/noMark S mark x≤1 := Rat.le_of_mul_le_mul_right (by simpa [mul] using lower) mark0
  unfold dropBias
  exact ⟨by grind,by grind⟩

theorem survivor_exact (S : State G) (mark : Fin m→Rat) (s : Rat) (x : Fin v)
    (active : S.active x=true) (s0 : 0<s) (lower : s≤noMark S mark x) :
    expectation (roundLaw S mark s) (addresses v m) (fun ω =>
      indicator (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x)) x))=s := by
  have exact' := joint_survival S [x] (by simp) (fun z hz => by
    obtain rfl := List.mem_singleton.mp hz
    exact active) (roundLaw S mark s)
  have rem : (fun ω : Address v m→Bool =>
      indicator ([x].all (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x))))) =
      (fun ω => indicator (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x)) x)) := by
    funext ω
    simp
  rw [rem] at exact'
  rw [exact']
  unfold silence
  rw [prod_map_append]
  simp only [roundLaw,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one]
  change noMark S mark x * (1-dropBias S mark s x)=s
  have h : 0<noMark S mark x := by grind
  have mul : (s/noMark S mark x)*noMark S mark x=s := Rat.div_mul_cancel (Rat.ne_of_gt h)
  unfold dropBias
  grind

/-- The row bound is enough to calibrate: remove the extra bit conditionally
only when the vertex escaped the original marks. -/
theorem calibrate_from_sum (S : State G) (mark : Fin m→Rat) (s : Rat) (x : Fin v)
    (valid : ∀ e, 0≤mark e ∧ mark e≤1)
    (row : ((markedPositions S [x]).map mark).sum≤1-s) :
    s≤noMark S mark x := by
  have b := avoid_bounds (markedPositions S [x]) mark (fun e _ => valid e)
  unfold noMark
  grind

end BHPT.Nibble
