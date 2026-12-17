module
public import BHPT.PathProgramEndpointGroups
public import BHPT.PathCDPinInvoice
public import BHPT.PathCLaunchLongCounts

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.AtomPrep.Parity BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b g j q m n t : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I} {L : SideLayout b}
local notation "V" => Fin (hostOrder b)

private theorem original_row_addresses (i : Fin g) :
    ((realAddresses C).filter (fun a=>a.1==i)).Perm
      ((List.finRange (C i).count).map (fun a=>(⟨i,a⟩ : CropAddress C))) := by
  have real : (realAddresses C).Nodup := ticket_nodup C
  have row : ((List.finRange (C i).count).map (fun a=>(⟨i,a⟩ : CropAddress C))).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange (C i).count).imp
    intro a b ne e
    exact ne (eq_of_heq (Sigma.mk.inj e).2)
  apply (List.perm_ext_iff_of_nodup (real.filter _) row).mpr
  intro a
  constructor
  · intro h
    have e := beq_iff_eq.mp (List.mem_filter.mp h).2
    obtain ⟨u,v⟩ := a
    change u=i at e
    subst u
    exact List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨real_mem _,beq_self_eq_true _⟩

theorem named_original_row_pins (i : Fin g) :
    (((realAddresses C).filter (fun a=>a.1==i)).flatMap (endsList I)).Perm
      (allRowEnds I i) := by
  have p := (original_row_addresses (C:=C) i).flatMap_right (endsList I)
  unfold allRowEnds OddActual.tipList
  rw [List.flatMap_map] at p
  rw [List.map_flatMap]
  exact p

theorem original_d_pins_exact (D : LaunchDeck L S j q m n t) (i : Fin j) :
    (originalDPins D i).Perm (allRowEnds I (D.dOwner i)) := named_original_row_pins _

theorem RawDTests.read_same_pins {A : List V} {o : V} {H : Graph (hostOrder b)}
    {raw : Fin j→V→Bool} {pin pins : Fin j→List V}
    {q : Nat} {F d ξ g : Rat}
    (base : RawDTests A o H raw pin q F d ξ g)
    (same : ∀ i,(pin i).Perm (pins i)) :
    RawDTests A o H raw pins q F d ξ g := by
  refine ⟨base.graph,base.guest,base.test2,?_,?_⟩
  · intro i x out fre
    rw [←(same i).countP_eq]
    exact base.test3 i x out fre
  · intro x out X nd rank all sep
    have h (i : Fin j) : decide (x∈pins i)=decide (x∈pin i) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact (same i).mem_iff.symm)
    have e : (fun i=>decide (x∈pins i) && X.all (raw i))=
        (fun i=>decide (x∈pin i) && X.all (raw i)) := by funext i; rw [h]
    rw [e]
    exact base.test4 x out X nd rank all sep

theorem long_pins_same_group (D : LaunchDeck L S j q m n t) (J : List (Fin g))
    (same : (List.finRange m).map D.fOwner=J) (kind : ∀ a : CropAddress C,a.1∈J→lengthAt a=11) :
    allLongPairs D=((realAddresses C).filter (fun a=>decide (a.1∈J))).map (endsAt I) := by
  unfold allLongPairs
  congr 1
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  rw [longSelect,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,decide_eq_true_eq]
  have own : (∃ i,D.fOwner i=a.1) ↔ a.1∈J := by
    rw [←same,List.mem_map]
    simp only [List.mem_finRange,true_and]
  exact ⟨fun h=>own.mp h.2,fun h=>⟨kind a h,own.mpr h⟩⟩

end BHPT.PathCase.StageG.CPanel
