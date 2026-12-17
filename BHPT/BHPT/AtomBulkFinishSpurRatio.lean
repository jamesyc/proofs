module
public import BHPT.AtomBulkFinishSpurGate

@[expose] public section

/-! # From every paid uniform leaf to its actual parent's observed slot -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α δ e ε μ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {H : List (HubPlacement v g)}
    {A : PublicBulk P K D b r α ρ}
    {L : BulkLocal S P I (rosterHome H) r p ρ} {F : SparsePalette v g}



open scoped Classical in
noncomputable def leafPrice (P : BulkPaint v g c) (I : BulkInk c)
    (Q : BulkGround (rosterHome H) r)
    (st : BulkStatus v g) (σ : BulkTape v g c) (i : Fin g) (y z : Fin v) : Rat :=
  if Q.common i [y,z] then
    edgeFactor P st σ I.ordinaryEdge y z*slotFactor P st σ I.ordinarySlot i y else 0

namespace BulkLocal
variable (L) (U : SpurChain L.root)
    (loose : L.Loose U)
    (W : BulkWindow A st σ δ e ε μ) (live : A.Active st σ (L.menu U false))
    (source : A.Active st σ (L.book false)) (cap : (v:Rat)*p≤α)
    (stock : InkSupply P I (F.ground H r) ρ)
    (prior : Trace v) (space : L.ground=(F.withEarlier H r prior).ground H r)

include stock in
theorem small_extra (y z : Fin v)
    (c : (F.ground H r).common S.guest [y,z]) :
    0≤L.prependPrice st σ y z ∧ L.prependPrice st σ y z≤ρ⁻¹*ρ⁻¹ := by
  have f := BulkDemand.slot_bound (Q:=F.ground H r) (U:=stock) (L:=L) (st:=st) (σ:=σ) y (c.1 y (by simp))
  have a := BulkDemand.edge_bound (Q:=F.ground H r) (U:=stock) (L:=L) (st:=st) (σ:=σ) y z
    ((List.pairwise_cons.mp c.2).1 z (by simp))
  exact ⟨Rat.mul_nonneg a.1 f.1,Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right a.2 f.1)
    (Rat.mul_le_mul_of_nonneg_left f.2 (Rat.le_trans a.1 a.2))⟩

include space in
theorem passPair (y z : Fin v) :
    (L.ground.exclusions S).pass [y,z]=true ↔
    (F.ground H r).common S.guest [y,z] ∧
      (L.ground.exclusions S).pass [y]=true ∧ (L.ground.exclusions S).pass [z]=true := by
  have sub : (L.ground.exclusions S).pass [y,z]=true →
      (F.ground H r).common S.guest [y,z] := by
    rw [space,F.earlier_split H r prior _ L.root]
    exact And.left
  have main : (F.ground H r).common S.guest [y,z] →
      ((L.ground.exclusions S).pass [y,z]=true ↔
      (L.ground.exclusions S).pass [y]=true ∧ (L.ground.exclusions S).pass [z]=true) := by
    intro c
    rw [space,F.earlier_split H r prior _ L.root,F.earlier_split H r prior _ L.root,
      F.earlier_split H r prior _ L.root]
    have a : (F.ground H r).common S.guest [y] := ⟨by simpa using c.1 y (by simp),by simp⟩
    have b : (F.ground H r).common S.guest [z] := ⟨by simpa using c.1 z (by simp),by simp⟩
    simp only [c,a,b,true_and,priorFar,BulkGround.front,BulkGround.clear,BulkGround.later,
      List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true,forall_and]
    grind
  exact ⟨fun h => ⟨sub h,(main (sub h)).mp h⟩, fun h => (main h.1).mpr h.2⟩

include loose W live cap source stock space in
theorem marked_product (t : LocalEdge S) (m : t∈S.graph.edges)
    (inside : t.high.val<S.free) (y z : Fin v) (tip : U.marked t.low.val=true) :
    let a := roleError K α ρ δ e ε μ
    let k := ρ⁻¹*ρ⁻¹
    BulkDeviation ((v:Rat)^2*(L.menu U false).arc st σ t y z-
      leafPrice P I (F.ground H r) st σ S.guest y z*
        ((v:Rat)*(L.book false).role st σ ⟨t.high.val,inside⟩ z))
      (a+k*a) (if (L.ground.exclusions S).pass [y] then 0 else
        k*BulkDemand.publicCap K α ρ δ e μ) True := by
  classical
  have d := L.marked_two U loose W live cap t m inside y z tip
  dsimp only at d
  have j := L.passPair prior space y z
  obtain ⟨l,q⟩ := single_size S.free _ z inside
  have b := L.price_old W source cap _ l (by rw [q];simp)
  rw [ask,q,List.length_singleton,Rat.pow_one] at b
  have n := L.slot_nonnegative W cap source ⟨t.high.val,inside⟩ z
  have r0 := Rat.le_of_lt (Rat.inv_pos.mpr L.rate)
  exact BulkDeviation.gated_product _ _ _ (common:=(F.ground H r).common S.guest [y,z])
    (fun x => j.trans (by rw [and_iff_right x])) (fun p => (j.mp p).1)
    (L.small_extra stock y z) d b n.1 n.2 (Rat.mul_nonneg r0 r0)

end BulkLocal
end BHPT.AtomPrep.PinMerge
