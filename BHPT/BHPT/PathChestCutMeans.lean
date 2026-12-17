module
public import BHPT.PathChestCutStocks

@[expose] public section

/-! Pass from the observed singleton-degree words to actual bank
sizes rather than assuming that the two density conventions agree. -/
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

include live sl sr tr in
theorem tracked_mass (a k : Bool) (z0 : 0≤z) :
    Near (degreeMultiplier k*((bankEdges E (degreeKey a k)).length:Rat))
      ((if k then side a else cross)*(b:Rat)*b) ((b:Rat)*z) := by
  have h := dense_near (List.finRange b)
    (fun i => (amount E.side (FStock.named L a i) k G:Rat))
    (fun i _ => tracks.degree_band live sl sr tr a k i)
    (by rw [List.length_finRange]; exact Rat.le_refl) z0
  rw [named_degrees E live sl sr,List.length_finRange] at h
  exact h

include live sl sr in
theorem tracked_quarter {c : Rat} (h : tracks L G A V (StageG.rate (fun _ => c) c δ) z)
    (z0 : 0≤z) (s : Bool) :
    Near (edgeDiag E.side G.edges s:Rat) ((G.edges.length:Rat)/4) ((b:Rat)*z) := by
  have x := tracked_mass E live sl sr h false true z0
  have y := tracked_mass E live sl sr h true true z0
  have p := tracked_mass E live sl sr h false false z0
  have q := congrArg (fun n : Nat => (n:Rat)) (bank_partition E)
  simp only [degreeMultiplier,degreeKey,ite_true,Bool.false_eq_true,ite_false] at x y p
  simp only [Rat.natCast_add] at q
  rw [bank_diagonal,Rat.intCast_natCast]
  obtain ⟨u,r⟩ := x
  obtain ⟨a,l⟩ := y
  obtain ⟨v,d⟩ := p
  cases s <;> constructor <;> grind only

include live sl sr tr in
theorem tracked_mean (a k : Bool) (z0 : 0≤z) (hb : 0<b) :
    Near ((if k then side a else cross)*(b:Rat))
      (degreeMultiplier k*((bankEdges E (degreeKey a k)).length:Rat)*(b:Rat)⁻¹) z := by
  have h := (tracked_mass E live sl sr tr a k z0).symm
  have p := Rat.natCast_pos.mpr hb
  have eq := Rat.inv_mul_cancel (b:Rat) (Rat.ne_of_gt p)
  obtain ⟨x,y⟩ := h
  constructor <;> apply Rat.le_of_mul_le_mul_right _ p
  · rw [Rat.add_mul,Rat.mul_assoc _ (b:Rat)⁻¹,eq,Rat.mul_one,Rat.mul_comm z]
    exact x
  · rw [Rat.mul_assoc _ (b:Rat)⁻¹,eq,Rat.mul_one,Rat.add_mul,Rat.mul_comm z]
    exact y

end BHPT.PathCase.StageG
