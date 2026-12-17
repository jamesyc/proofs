module
public import BHPT.PathCPanelTests

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

open J1Census

def Drawn (A : List V) (L : SideLayout b) (H : Graph (hostOrder b))
    (S : List (V→Bool)) (z : Rat) :=
  ∀ p∈probes H S, ∀ q∈probes H S, Near (counted L p q) (fee b A p q) z

/-- All panels on the same actual labelled board as the optional
oriented endpoint tests and weighted one-label J₁ stars. -/
theorem draw {κ : Type}
    (o : V) (A : List V) (H : Graph (hostOrder b)) (S : List (V→Bool))
    (K M Q : Nat) (nd : A.Nodup) (len : A.length=2*b) (bn : 1≤b)
    (out : o∉A) (cover : ∀ x, x≠o → x∈A)
    (U : List κ)
    (many : (S.length*(hostOrder b+1)^8)^2+U.length+A.length≤(2*b)^K)
    (E : κ→List (V×V)) (s t : κ→Bool)
    (active : ∀ i∈U,∀ e∈E i,e.1∈A ∧ e.2∈A ∧ e.1≠e.2)
    (cap : ∀ i∈U,∀ x∈A,(E i).countP (contains x)≤M)
    (B : List (V×V)) (ba : ∀ e∈B,e.1∈A ∧ e.2∈A ∧ e.1≠e.2)
    (bc : ∀ x∈A, ∀ y∈A, y≠x →
      B.countP (fun e => decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x))) ≤ Q)
    (z : Rat) (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 (max M Q):Nat):Rat)≤1/2)
    (variance :
      let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 (max M Q):Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2) :
    ∃ W : List V, ∃ wp : W.Perm A,
      let L := layoutOfDraw o W (wp.length_eq.trans len) (wp.nodup_iff.mpr nd)
        (fun h => out (wp.mem_iff.mp h)) (fun x h => wp.mem_iff.mpr (cover x h))
      Drawn A L H S z ∧
      (∀ i∈U,
        let μ := ((E i).length:Rat)*((sideWays b (s i) (t i):Rat) *
          ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)));
        let X := endpointScore b (E i) (s i) (t i) W;
        -z<X-μ ∧ X-μ<z) ∧
      (∀ x∈A, Near (mateScore B x W) ((star B x).length/2:Rat) z) := by
  have budget : (board H S).length+U.length+A.length≤(2*b)^K :=
    by have h:=card H S; omega
  obtain ⟨W,wp,obs,oe,om⟩ := choose_stageC_mate_stars A K M Q nd len bn
    (board H S) U budget Prod.fst Prod.snd E s t active cap B ba bc z z0 jump variance
  refine ⟨W,wp,?_,oe,om⟩
  intro p hp q hq
  have mem : (p,q)∈board H S :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  have h := obs (p,q) mem
  change -z<permIndexScore b (fun x y => p x && q y) W - fee b A p q ∧
    permIndexScore b (fun x y => p x && q y) W - fee b A p q < z at h
  rw [realized (wp.length_eq.trans len) (wp.nodup_iff.mpr nd)
    (fun h => out (wp.mem_iff.mp h)) (fun x h => wp.mem_iff.mpr (cover x h))] at h
  exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.StageG.CPanel
