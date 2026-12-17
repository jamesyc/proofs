module
public import BHPT.SmallCoreHeavyRawInitial
public import BHPT.SmallCoreFinalStock

@[expose] public section

/-! In a concentrated block, pay the exact complement of the placed
original core edges. Offset coordinates are identified with tickets
of their actual original parent in the final frame, not just counts. -/
namespace BHPT.SmallCore.Heavy.Raw
open BlockEligibility DiffuseOwner SampleFactorial.Tickets
variable {F : Family b} {θ : Rat} {n r : Nat}
variable (count : ∀ i,(heavyList (F i) θ n).length=r) (size : 2^r≤b)
variable {E : State F} (h : FullCore E)
variable (kept : ((rawRoster F θ n r count).initial size).KeepsOriginal E)

include kept

private theorem native_site_stays (i : Fin b) (j : Fin r) :
    let u := (rawRoster F θ n r count).site i j
    u∈E.live i ∧ (E.placement i).image u=translated size i j := by
  let R := rawRoster F θ n r count
  have live : R.site i j∈(R.initial size).live i :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  obtain ⟨there,host⟩ := kept i (R.site i j) live
  exact ⟨there,host.trans (R.actualImage_site size i j)⟩

theorem native_role_tickets (i : Fin b) (j : Fin r) :
    (roleCopies (MultiLeaf.copies h.frames) size i j).Perm
      (atParent h.frames ⟨i,(rawRoster F θ n r count).site i j⟩) := by
  let s : Site F := ⟨i,(rawRoster F θ n r count).site i j⟩
  obtain ⟨live,addr⟩ := native_site_stays count size kept i j
  have nd : (roleCopies (MultiLeaf.copies h.frames) size i j).Nodup := (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup nd (at_parent_nodup _ s)).mpr
  intro e
  rw [roleCopies_mem,at_parent_iff]
  have orig := ticket_parent_names h.frames ((at_parent_iff h.frames).mpr
    (rfl : parentOf h.frames e=parentOf h.frames e))
  have position : parentImage h.frames s=translated size i j := addr
  constructor
  · intro eq
    have left := orig.1.symm.trans eq.1
    have right := orig.2.symm.trans (eq.2.trans position.symm)
    have actualLive := h.parent_live e
    generalize g : parentOf h.frames e=q at left right actualLive ⊢
    obtain ⟨k,u⟩ := q
    change k=i at left
    subst k
    have vertex : u=s.2 := (E.placement i).injectiveOn actualLive live right
    cases vertex
    rfl
  · intro eq
    rw [eq] at orig
    exact ⟨orig.1,orig.2.trans position⟩

theorem native_role_count (i : Fin b) (j : Fin r) :
    (roleCopies (MultiLeaf.copies h.frames) size i j).length=weight F θ n r count i j := by
  rw [(native_role_tickets count size h kept i j).length_eq,h.packet_length]
  rfl

theorem native_primary_stock (pos : 0<r) (i : Fin b) :
    (primaryCopies (MultiLeaf.copies h.frames) i).length=weight F θ n r count i ⟨0,pos⟩ := by
  have eq : roleCopies (MultiLeaf.copies h.frames) size i ⟨0,pos⟩=
      primaryCopies (MultiLeaf.copies h.frames) i := by
    unfold roleCopies primaryCopies
    rw [translate_zero size i pos]
  rw [←eq,native_role_count count size h kept]

theorem native_pay_primary (noSwap : E.Nonreciprocal) (ρ : Rat) (θρ : θ≤ρ)
    (concentrated : ∀ i,∃ x∈(F i).coreLabels, ρ*(n:Rat)<(DiffuseOwner.tipCount (F i) x:Rat))
    (small : (b:Rat)≤ρ*(n:Rat)) :
    Nonempty (PrimaryBill h.openGraph (MultiLeaf.copies h.frames) E.occupied) := by
  apply pay_primary _ _ _ (fun {x y} ne hit => noSwap x y ne hit)
  intro i
  obtain ⟨pos,wt⟩ := primary_greater F θ n r count i ρ θρ (concentrated i)
  rw [native_primary_stock count size h kept pos i]
  exact Rat.natCast_le_natCast.mp (Rat.le_trans small (Rat.le_of_lt wt))

end BHPT.SmallCore.Heavy.Raw

namespace BHPT.SmallCore.Heavy
open BlockEligibility DiffuseOwner SampleFactorial.Tickets

abbrev NativePrimary {F : Family b} {E : State F} (h : FullCore E) :=
  PrimaryBill h.openGraph (MultiLeaf.copies h.frames) E.occupied

namespace NativePrimary
variable {F : Family b} {E : State F} {h : FullCore E} (P : NativePrimary h)

/-- One pair of original leaf ID and final head for each actual
unused host edge, in its enumerated order. -/
noncomputable def paid : List (Copy h.frames × Fin b) :=
  h.openGraph.edges.attach.map (fun e => (P.pay e,primaryHead E.occupied e.val))

theorem paid_ids : P.paid.map Prod.fst=P.spent := by
  unfold paid PrimaryBill.spent
  rw [List.map_map]
  rfl

theorem paid_unique : (P.paid.map Prod.fst).Nodup := by
  rw [P.paid_ids]
  exact P.spent_nodup

theorem paid_at_own (v : Copy h.frames × Fin b) (vm : v∈P.paid) :
    (MultiLeaf.copies h.frames).left v.1=(MultiLeaf.copies h.frames).right v.1 := by
  apply P.every_spent_primary v.1
  rw [←P.paid_ids]
  exact List.mem_map.mpr ⟨v,vm,rfl⟩

theorem paid_head_free (v : Copy h.frames × Fin b) (vm : v∈P.paid) :
    v.2∉E.occupied ((MultiLeaf.copies h.frames).left v.1) := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp vm
  change primaryHead E.occupied e.val∉E.occupied ((MultiLeaf.copies h.frames).left (P.pay e))
  rw [P.exactGuest e]
  exact P.headFree e

theorem paid_guest_heads_distinct (a c : Copy h.frames × Fin b)
    (am : a∈P.paid) (cm : c∈P.paid)
    (guest : (MultiLeaf.copies h.frames).left a.1=(MultiLeaf.copies h.frames).left c.1)
    (head : a.2=c.2) : a=c := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp am
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp cm
  change (MultiLeaf.copies h.frames).left (P.pay e)=(MultiLeaf.copies h.frames).left (P.pay f) at guest
  rw [P.exactGuest e,P.exactGuest f] at guest
  have eq := PrimaryBill.primary_heads_distinct (H:=h.openGraph) (occ:=E.occupied) guest head
  cases eq
  rfl

noncomputable def paidName (v : Copy h.frames × Fin b) : Orientation.Arc b :=
  Orientation.name ((MultiLeaf.copies h.frames).right v.1,v.2)

theorem paid_names : P.paid.map paidName=h.openGraph.edges.map Subtype.val := by
  have mapName (e : {e // e∈h.openGraph.edges}) :
      paidName (P.pay e,primaryHead E.occupied e.val)=e.val.val := by
    unfold paidName
    dsimp only []
    rw [P.exactParent e]
    have addr := primary_tail_incident E.occupied e.val
    have name := congrArg Subtype.val (other_recovers _ _ addr)
    rw [Leaf.name_ofDistinct] at name
    exact name
  unfold paid
  calc
    _ = (h.openGraph.edges.attach.map Subtype.val).map Subtype.val := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left (fun e _ => mapName e)
    _ = _ := by rw [List.attach_map_subtype_val]

theorem paid_exact_partition (reserved : E.Reserved) (unique : E.DistinctOriginal) :
    (MultiLeaf.oldNames h.frames ++ P.paid.map paidName).Perm
      ((Edge.graphComplete b).edges.map Subtype.val) := by
  rw [P.paid_names]
  exact h.physical_partition reserved unique

theorem paid_spent_residual : P.live=residualGraph h.frames P.spent := rfl

end NativePrimary
end BHPT.SmallCore.Heavy
