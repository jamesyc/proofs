module
public import BHPT.AtomBulkFinishDoorBasis

@[expose] public section

/-! # Actual first-child edge at a specified boundary host

No Markov transition is exposed twice. A first-child estimate is
used only when this is the sole attachment. Both contacts of a
two-ended atom are charged to the actual link count at this host.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α δ e ε μ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {H : List (HubPlacement v g)}
    {A : PublicBulk P K D b r α ρ}
    {L : BulkLocal S P I (rosterHome H) r p ρ} {F : SparsePalette v g}



open scoped Classical in
noncomputable def postedEdge (P : BulkPaint v g c) (w : Fin c)
    (Q : BulkGround (rosterHome H) r)
    (st : BulkStatus v g) (σ : BulkTape v g c) (y z : Fin v) :=
  if y∉Q.banned (.inl z) then edgeFactor P st σ w y z else 0

open scoped Classical in
noncomputable def postedSlot (P : BulkPaint v g c) (w : Fin c)
    (Q : BulkGround (rosterHome H) r)
    (st : BulkStatus v g) (σ : BulkTape v g c) (i : Fin g) (y : Fin v) :=
  if Q.common i [y] then slotFactor P st σ w i y else 0

namespace BulkLocal
variable (L) (U : SpurChain L.root)
    (W : BulkWindow A st σ δ e ε μ) (live : A.Active st σ (L.menu U false))
    (cap : (v:Rat)*p≤α)
    (stock : InkSupply P I (F.ground H r) ρ)
    (prior : Trace v) (space : L.ground=(F.withEarlier H r prior).ground H r)

noncomputable def ordinary (st : BulkStatus v g) (σ : BulkTape v g c)
    (Q : BulkGround (rosterHome H) r) (y z : Fin v) : Rat :=
  postedEdge P I.ordinaryEdge Q st σ y z*
    (postedSlot P I.ordinarySlot Q st σ S.guest y*((v:Rat)*L.source.forward z y))

include stock in
theorem ordinary_nonneg (y z : Fin v) : 0≤L.ordinary st σ (F.ground H r) y z := by
  unfold ordinary
  apply Rat.mul_nonneg
  · unfold postedEdge
    split
    · rename_i h
      exact (BulkDemand.edge_bound (Q:=F.ground H r) (L:=L) (U:=stock) (st:=st) (σ:=σ) y z h).1
    exact Rat.le_refl
  apply Rat.mul_nonneg
  · unfold postedSlot
    split
    · rename_i h
      exact (BulkDemand.slot_bound (Q:=F.ground H r) (L:=L) (U:=stock) (st:=st) (σ:=σ) y (h.1 y (by simp))).1
    exact Rat.le_refl
  exact Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg L.source z y)

include W live cap stock space in
theorem unique_first (j : Fin S.fixed) (only : S.fixed=1) (y : Fin v) :
    (v:Rat)*(L.menu U false).arc st σ (L.root.exterior j) y (S.anchor j) ≤
      L.ordinary st σ (F.ground H r) y (S.anchor j)+roleError K α ρ δ e ε μ := by
  let t := L.root.exterior j
  have pos : 0<S.fixed := by omega
  have sole : L.root.primaryIndex pos=j := Fin.ext (by
    have q := L.root.index pos
    change L.root.primary=j.val
    omega)
  have main : t.high.val=S.free+L.root.primary := by
    change _=S.free+(L.root.primaryIndex pos).val
    rw [sole]
    exact (L.root.exterior_spec j).2.1
  have mem : t∈S.graph.edges := (L.root.exterior_spec j).1
  let x : Fin S.free := ⟨t.low.val,edge_free L.incident _ mem⟩
  have root : x.val+1=S.free := L.root.root t mem main
  have nice : ¬L.root.Special x.val := by
    rintro ⟨u,_,h,_,ne⟩
    have a := u.high.isLt
    have q := L.root.index pos
    omega
  rw [BulkMenu.external_arc,ite_eq_left (rfl : S.anchor j=S.anchor j)]
  have q := W.role live (L.marked_rule U false cap) L.root x y nice
  rw [PublicBulk.active_mask live] at q
  let u := L.root.start L.trials.order_pos
  have boundary : u=S.anchor j := by unfold u; rw [RootedBulk.start,dite_eq_left pos,sole]
  have e : (L.menu U false).primaryFactor st σ L.root x.val y=
      edgeFactor P st σ I.ordinaryEdge y (S.anchor j) := by
    change (L.book false).primaryFactor st σ _ _ _=_
    rw [L.first_charge,dite_eq_left pos,ite_eq_left root,sole]
  have k : price (L.marked_rule U false cap).steps (single S.free x.val y)=L.source.forward (S.anchor j) y :=
    (U.first_kernel L.trials pos _ root y u).trans (congrArg (fun x => L.source.forward x y) boundary)
  rw [e,k] at q
  by_cases hit : (L.menu U false).mask [y]=true
  · have enters : (L.ground.exclusions S).pass [y]=true := hit
    rw [space,F.earlier_split H r prior _ L.root] at enters
    obtain ⟨one,_,first,_⟩ := enters
    have free : y∉(F.ground H r).banned (.inl (S.anchor j)) := sole ▸ first pos y (by simp)
    rw [ite_eq_left hit] at q
    rw [ordinary,postedSlot,postedEdge,ite_eq_left one,ite_eq_left free]
    have hi := q.2
    exact (show ∀ a b c d u e : Rat, a*b-a*(c*d*u)≤e→a*b≤d*(c*(a*u))+e by intros;grind)
      _ _ _ _ _ _ hi
  rw [ite_eq_right hit] at q
  have z := L.ordinary_nonneg (st:=st) (σ:=σ) stock y (S.anchor j)
  have hi := q.2
  rw [show ∀ x:Rat,x-0=x by intros;grind] at hi
  exact Rat.le_trans hi (by grind)

end BulkLocal
end BHPT.AtomPrep.PinMerge
