module
public import BHPT.SmallCoreActualSelectedMeasure
public import BHPT.SmallCoreExceptionalNamedCells

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted MultiLeaf DiffuseOwner
variable {m w : Nat} {F : Family m} {H : Graph w}

private def prevNamedCell (a : Fin 3) : Fin 3 :=
  if a.val=0 then 2 else ⟨a.val-1,by have h := a.isLt;omega⟩

private theorem pred_other (a : Fin 3) : a≠prevNamedCell a := by
  intro h
  have e := congrArg Fin.val h
  by_cases z : a.val=0
  · rw [prevNamedCell,ite_eq_left z] at e
    change a.val=2 at e
    omega
  · rw [prevNamedCell,ite_eq_right z] at e
    change a.val=a.val-1 at e
    omega

private theorem incoming_pair (cell : Fin m→Fin 3) (x y : Fin m)
    (member : x∈incoming cell y) : cell x=cell y ∨ cell x=prevNamedCell (cell y) := by
  have h := incoming_cells cell x y member
  rcases h with eq|previous|⟨cx,cy⟩
  · exact .inl (Fin.ext eq)
  · refine .inr (Fin.ext ?_)
    unfold prevNamedCell
    split <;> simp_all <;> omega
  · refine .inr (Fin.ext ?_)
    simp [prevNamedCell,cx,cy]

variable (Q : Frames F H) (U : List (Fin w)) (len : U.length=m)

/-- Transfer the existing static two-cell guarantee to final physical
incoming fan weight. A particular named original site is counted
once because the surviving physical roster is injective. -/
theorem selected_of_images_pair (sites : (i : Fin m)→List (Fin (F i).order))
    (nd : ∀ i,(sites i).Nodup) (live : ∀ i,sites i⊆(Q i).live)
    (selects : ∀ i u,u∈sites i→(Q i).placed.image u∈U) (names : U.Nodup)
    (unspent : ∀ i u,u∈sites i→∀ t,t∈withheldLeaves (F i).graph u→t∉(Q i).live)
    (place : (i : Fin m)→Fin (F i).order→Fin 3)
    (pair : ∀ i j k,j≠k→mass ((sites i).filter (fun u=>place i u==j)) (tipCount (F i))+
      mass ((sites i).filter (fun u=>place i u==k)) (tipCount (F i))≤6800*m)
    (cell : Fin m→Fin 3)
    (aligned : ∀ i u,u∈sites i→∀ x,(Q i).placed.image u=rosterAt U len x→place i u=cell x) :
    ∀ y i,mass (incoming cell y) (fun x=>(selected_of_images Q U len sites nd live selects).weight x i)≤6800*m := by
  intro y i
  let a := cell y
  let b := prevNamedCell a
  let price := tipCount (F i)
  let picked := fun x u => (Q i).placed.image u=rosterAt U len x
  let cellPay := fun c u => if place i u=c then price u else 0
  have bill (x : Fin m) : (selected_of_images Q U len sites nd live selects).weight x i =
      mass (sites i) (fun u=>if picked x u then price u else 0) :=
    selected_of_images_weight Q U len sites nd live selects names unspent x i
  have sum : mass (incoming cell y) (fun x=>(selected_of_images Q U len sites nd live selects).weight x i) =
      mass (sites i) (fun u=>mass (incoming cell y) (fun x=>if picked x u then price u else 0)) := by
    unfold mass
    rw [List.map_congr_left (fun (x : Fin m) _ => bill x)]
    exact mass_exchange _ _ _
  rw [sum]
  have row (u : Fin (F i).order) (um : u∈sites i) :
      mass (incoming cell y) (fun x=>if picked x u then price u else 0)≤cellPay a u+cellPay b u := by
    let L := (incoming cell y).filter (fun x=>decide (picked x u))
    have e : mass (incoming cell y) (fun x=>if picked x u then price u else 0)=mass L (fun _=>price u) := by
      unfold L mass
      rw [DegreeLedger.sum_filter_as_weight]
      simp only [decide_eq_true_eq]
    rw [e,mass_const]
    by_cases empty : L=[]
    · rw [empty,List.length_nil,Nat.mul_zero]
      exact Nat.zero_le _
    obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil L empty
    rcases List.mem_filter.mp xm with ⟨xin,inAt⟩
    have id := of_decide_eq_true inAt
    have clen : L.length≤1 := by
      have sub : L⊆[x] := fun z zm => List.mem_singleton.mpr
        (roster_at_injective U len names ((of_decide_eq_true (List.mem_filter.mp zm).2 : picked z u).symm.trans id))
      exact List.Nodup.length_le_of_subset ((List.nodup_finRange m).filter _ |>.filter _) sub
    have cap : price u*L.length≤price u :=
      Nat.le_trans (Nat.mul_le_mul_left _ clen) (by simp)
    have tag := aligned i u um x id
    rcases incoming_pair cell x y xin with p|p
    · exact Nat.le_trans cap (show price u≤cellPay a u+cellPay b u by
        rw [show cellPay a u=price u from ite_eq_left (tag.trans p)]
        exact Nat.le_add_right _ _)
    · exact Nat.le_trans cap (show price u≤cellPay a u+cellPay b u by
        rw [show cellPay b u=price u from ite_eq_left (tag.trans p)]
        exact Nat.le_add_left _ _)
  have total := DegreeLedger.sum_map_le (sites i) _ _ row
  rw [Graph.sum_map_add] at total
  have calcCell (j : Fin 3) : mass (sites i) (cellPay j)=mass ((sites i).filter (fun u=>place i u==j)) (tipCount (F i)) := by
    unfold cellPay mass
    rw [DegreeLedger.sum_filter_as_weight]
    simp only [beq_iff_eq,price]
  change mass (sites i) (fun u=>mass (incoming cell y) (fun x=>if picked x u then price u else 0))≤
    mass (sites i) (cellPay a)+mass (sites i) (cellPay b) at total
  rw [calcCell,calcCell] at total
  exact Nat.le_trans total (pair i a b (pred_other a))

theorem selected_of_images_two (sites : (i : Fin m)→List (Fin (F i).order))
    (nd : ∀ i,(sites i).Nodup) (live : ∀ i,sites i⊆(Q i).live)
    (selects : ∀ i u,u∈sites i→(Q i).placed.image u∈U) (names : U.Nodup)
    (unspent : ∀ i u,u∈sites i→∀ t,t∈withheldLeaves (F i).graph u→t∉(Q i).live)
    {kind : Fin m→Bool} (book : NamedCellBook sites (fun i=>tipCount (F i)) kind m)
    (cell : Fin m→Fin 3)
    (aligned : ∀ i u,u∈sites i→∀ x,(Q i).placed.image u=rosterAt U len x→book.place i u=cell x) :
    ∀ y i,mass (incoming cell y) (fun x=>(selected_of_images Q U len sites nd live selects).weight x i)≤6800*m := by
  exact selected_of_images_pair Q U len sites nd live selects names unspent book.place
    (fun i j k ne=>Nat.le_of_lt (book.pair i j k ne)) cell aligned

end BHPT.SmallCore.ExceptionalSelected
