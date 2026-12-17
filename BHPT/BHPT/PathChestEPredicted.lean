module
public import BHPT.PathChestCutFrequency

@[expose] public section

/-! Exact menu masses supply the comparison between the predicted
D rates and the planned E rates. The graph is simple, so this
does not require selecting a separate E payment. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

variable {L : SideLayout b} {j : Nat}
  {A : List (Fin j×Fin b)} {V : Fin j→List (Fin (hostOrder b))}
  {side : Bool→Rat} {cross : Rat} {δ : Role→Rat} {z : Rat}
  (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)
  (tr : tracks L G A V (StageG.rate side cross δ) z)
variable {Δ : Rat} (M : MenuPlan E.roster.templates 8 17 Δ)
  (legal : ∀ a∈M.T,E.roster.positionLegal a)

def bankRetention : Literal b j→Rat
  | .side p => bankFraction E (some p.plus)
  | .cross _ _ => bankFraction E none
  | .mask _ _ | .task _ => 1

include M legal in
theorem keep_unit (x : Literal b j) : 0≤bankRetention E x ∧ bankRetention E x≤1 := by
  cases x with
  | side p => exact bankFraction_range E M legal (some p.plus)
  | cross _ _ => exact bankFraction_range E M legal none
  | mask _ _ | task _ => exact ⟨show (0:Rat)≤1 by decide, Rat.le_refl⟩

include M legal in
theorem bankOwed_cap (k : Option Bool) : bankOwed E k≤(bankEdges E k).length := by
  have h := Rat.mul_le_mul_of_nonneg_right (bankFraction_range E M legal k).2
    (Rat.natCast_nonneg (a:=(bankEdges E k).length))
  rw [exact_fraction E M legal,Rat.one_mul] at h
  exact Rat.natCast_le_natCast.mp h

include live sl sr M legal in
theorem owed_caps :
    (∀ s,2*owed E s≤b*(b-1)) ∧ transverse E ≤ b*b := by
  have same (s : Bool) : (bankEdges E (some s)).length=sideStock L G s := by
    exact Int.ofNat_inj.mp ((bank_diagonal E s).symm.trans (edge_stock live E.side sl sr s))
  refine ⟨fun a => Nat.le_trans (Nat.mul_le_mul_left 2
    (Nat.le_trans (bankOwed_cap E M legal (some a)) (Nat.le_of_eq (same a)))) (side_capacity L G a),?_⟩
  have rem := bank_partition E
  rw [same,same,←all_stock live] at rem
  have eq : (bankEdges E none).length=crossStock L G := by omega
  exact Nat.le_trans (bankOwed_cap E M legal none) (eq ▸ cross_capacity L G)

include live sl sr M legal in
theorem planned_unit (hb : 1<b) (du : ∀ a,0≤δ a ∧ δ a≤1) (x : Literal b j) :
    0≤plannedPrice E δ x ∧ plannedPrice E δ x≤1 := by
  have cap := owed_caps E live sl sr M legal
  cases x with
  | side p => exact ratio_one (Nat.mul_pos (by omega) (by omega)) (cap.1 p.plus)
  | cross _ _ => exact ratio_one (Nat.mul_pos (by omega) (by omega)) cap.2
  | mask _ a => cases a; exact du .x; exact du .y
  | task _ => exact du .z

end BHPT.PathCase.StageG
