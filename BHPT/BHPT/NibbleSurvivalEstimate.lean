module
public import BHPT.NibblePairCharge

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def addressIncidence (S : State G) (x : Fin v) (e : Fin m) : Bool :=
  (G.support e).all S.active && decide (x∈G.support e)

theorem any_incidence (S : State G) (X : List (Fin v)) (e : Fin m) :
    touching S X e=true ↔ 0<incidences X (addressIncidence S) e := by
  unfold touching incidences count
  rw [List.length_pos_iff_exists_mem]
  simp only [Bool.and_eq_true_iff,List.any_eq_true,decide_eq_true_eq,List.mem_filter,addressIncidence]
  constructor
  · rintro ⟨ha,x,hx,hX⟩
    exact ⟨x,hX,ha,hx⟩
  · rintro ⟨x,hX,ha,hx⟩
    exact ⟨ha,x,hx,hX⟩

theorem products_filter (L : List α) (t : α→Bool) (f : α→Rat) :
    ((L.filter t).map f).prod = (L.map fun a => if t a then f a else 1).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons]
    cases h : t a <;> simp [h,ih]

theorem jointAvoid_noMark (S : State G) (X : List (Fin v)) (mark : Fin m→Rat) :
    jointAvoid X (List.finRange m) (addressIncidence S) mark =
      ((markedPositions S X).map fun e => 1-mark e).prod := by
  unfold jointAvoid markedPositions
  rw [products_filter]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  simp only [any_incidence]

theorem separateAvoid_noMark (S : State G) (X : List (Fin v)) (mark : Fin m→Rat) :
    separateAvoid X (List.finRange m) (addressIncidence S) mark = (X.map (noMark S mark)).prod := by
  unfold separateAvoid noMark markedPositions
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  rw [products_filter]
  simp [touching,addressIncidence]

theorem product_constant (L : List α) (x : Rat) : (L.map fun _ => x).prod=x^L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Rat.pow_succ,Rat.mul_comm,ih]

/-- Exact single survival, and a bounded positive error for joint survival.
Only the sum of repeated physical mark addresses is charged, not the
larger mass of marks merely touching one otherwise independent host. -/
theorem calibrated_joint_survival (S : State G) (X : List (Fin v)) (nd : X.Nodup)
    (active : ∀ x∈X, S.active x=true) (mark : Fin m→Rat) (s b : Rat)
    (sp : 0<s) (b0 : 0≤b) (valid : ∀ e, 0≤mark e ∧ mark e≤1)
    (rows : ∀ x∈X, ((markedPositions S [x]).map mark).sum ≤ 1-s)
    (pairs : ∀ x∈X, ∀ y∈X, x≠y →
      pairMass (List.finRange m) (addressIncidence S) mark x y≤b) :
    (let p := expectation (roundLaw S mark s) (addresses v m) (fun ω =>
      indicator (X.all (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x)))));
    0≤p-s^X.length ∧ p-s^X.length≤(X.length:Rat)*(X.length:Rat)*(X.length:Rat)*b) := by
  dsimp
  let D := (X.map fun x => 1-dropBias S mark s x).prod
  let J := jointAvoid X (List.finRange m) (addressIncidence S) mark
  let A := separateAvoid X (List.finRange m) (addressIncidence S) mark
  have exact' := joint_survival S X nd active (roundLaw S mark s)
  have j : ((silence S X).map fun z => 1-roundLaw S mark s z.1).prod=J*D := by
    unfold silence
    rw [prod_map_append]
    simp only [List.map_map,Function.comp_def,roundLaw]
    rw [← jointAvoid_noMark]
  rw [exact',j]
  have lower x (hx : x∈X) : s≤noMark S mark x :=
    calibrate_from_sum S mark s x valid (rows x hx)
  have hD := avoid_bounds X (dropBias S mark s) (fun x hx =>
    drop_legal S mark s x sp (lower x hx))
  have each x (hx : x∈X) : noMark S mark x*(1-dropBias S mark s x)=s := by
    have h : 0<noMark S mark x := by have a := lower x hx; grind
    have main : (s/noMark S mark x)*noMark S mark x=s := Rat.div_mul_cancel (Rat.ne_of_gt h)
    unfold dropBias
    grind
  have a : A*D=s^X.length := by
    dsimp [A,D]
    rw [separateAvoid_noMark,← prod_map_mul]
    have ee : X.map (fun x => noMark S mark x*(1-dropBias S mark s x))=X.map (fun _ => s) :=
      List.map_congr_left each
    rw [ee,product_constant]
  have hO := overlap_bound X (List.finRange m) (addressIncidence S) mark (fun e _ => valid e)
  have up := repeated_pair_bound X (List.finRange m) (addressIncidence S) mark nd b b0
    (fun e _ => (valid e).1) pairs
  have small := Rat.le_trans hO.2 up
  have hD0 : 0≤D := hD.1
  have hD1 : D≤1 := hD.2.2
  change 0≤J-A ∧ J-A≤_ at hO
  change J-A≤_ at small
  have p0 := Rat.mul_nonneg hO.1 hD0
  have p1 := Rat.mul_le_mul_of_nonneg_left hD1 hO.1
  rw [←a]
  exact ⟨by grind,by grind⟩

end BHPT.Nibble
