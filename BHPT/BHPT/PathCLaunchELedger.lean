module
public import BHPT.PathCLaunchPanel

@[expose] public section

/-! A single physical Stage C error bill. With (R) a per-phase
occurrence cap, chronological edits cost at most (2R) in host columns,
(11+6R) in free rows and (2(1+R)) in deleted E pins. The long diagonal's
global normalization cost is kept separate (a number of paths, not visits
at one host). This does not assume any relation between unrelated draws. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge

local notation "CRow" r => (11+6*r : Nat)
local notation "CHost" r => (2*r : Nat)
local notation "CEdge" r => (4*r : Nat)
local notation "CQuota" r => (1+r : Nat)

structure TransportPrices (r : Nat) (ξ z E : Rat) : Prop where
  rootErr : (r:Rat)≤E
  oldInput : ξ≤E
  drawInput : z≤E
  floor : 1≤E

theorem TransportPrices.nested {r : Nat} {ξ z E : Rat} (P : TransportPrices r ξ z E) :
    ((CQuota r:Nat):Rat)≤2*E ∧
      ((((CHost r)+(CHost r)):Nat):Rat)+ξ≤5*E ∧
      radius (CEdge r) (CRow r) ξ z ≤70*E ∧
      ((CEdge r:Nat):Rat)+ξ+((2*(CQuota r:Nat):Nat):Rat)≤9*E ∧
      ξ+((CHost r:Nat):Rat)≤3*E := by
  have h := P.rootErr
  have i := P.oldInput
  have j := P.drawInput
  have k := P.floor
  unfold radius
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  constructor
  · grind only
  constructor
  · grind only
  constructor
  · grind only
  constructor <;> grind only

structure ESizeSlack {b j q n m t : Nat} (s : EScale b j q n m t) (E : Rat) : Prop where
  jobs : 2*E≤s.Q.jobErr
  masks : 5*E≤s.Q.maskErr
  ends : 5*E≤s.Q.endErr
  old : 70*E≤s.oldErr
  anchors : (b:Rat)*(3*E)≤s.γ
  stars : 3*E≤s.jerr

theorem TransportPrices.old_payment {r : Nat} {ξ z E : Rat} (P : TransportPrices r ξ z E)
    {b j q n m t : Nat} {s : EScale b j q n m t} (A : ESizeSlack s E) :
    ((CQuota r:Nat):Rat)≤s.Q.jobErr ∧
      ((((CHost r)+(CHost r)):Nat):Rat)+ξ≤s.Q.maskErr ∧
      ((((CHost r)+(CHost r)):Nat):Rat)+ξ≤s.Q.endErr ∧
      radius (CEdge r) (CRow r) ξ z ≤s.oldErr ∧
      ((CEdge r:Nat):Rat)+ξ+((2*(CQuota r:Nat):Nat):Rat)≤s.oldErr ∧
      (b:Rat)*(ξ+((CHost r:Nat):Rat))≤s.γ ∧
      ξ+((CHost r:Nat):Rat)≤s.jerr := by
  obtain ⟨a,b',c,d,e⟩ := P.nested
  have f := A.old
  have e0 : (0:Rat)≤E := by have k := P.floor; grind only
  have h : 9*E≤70*E := Rat.mul_le_mul_of_nonneg_right (by decide) e0
  exact ⟨Rat.le_trans a A.jobs,Rat.le_trans b' A.masks,Rat.le_trans b' A.ends,
    Rat.le_trans c A.old,Rat.le_trans d (Rat.le_trans h f),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left e Rat.natCast_nonneg) A.anchors,
    Rat.le_trans e A.stars⟩

end BHPT.PathCase.StageG.CPanel
