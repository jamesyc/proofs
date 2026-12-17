module
public import BHPT.SmallCoreDiffuseFactor
public import BHPT.SmallCoreExceptionalSerial
public import BHPT.SmallCoreOwnerTickets

@[expose] public section

namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
open Weighted.Hybrid.TinyTape MaskCoins.Wide
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) {E : Ledger F 3} (h : FullCore E.block)

noncomputable def ordinaryTickets (x i : Fin b) : List (Copy h.frames) :=
  bucket ((A.nativeRows h).near x) (MultiLeaf.copies h.frames).left i

noncomputable def ordinaryWeight (x i : Fin b) : Rat :=
  ((A.ordinaryTickets h x i).length:Rat)/exactMean F

theorem ordinary_ticket_ends {x i : Fin b} {e : Copy h.frames}
    (em : e∈A.ordinaryTickets h x i) :
    (MultiLeaf.copies h.frames).left e=i ∧
    (MultiLeaf.copies h.frames).right e=x ∧ A.isOrd (parentOf h.frames e)=true := by
  obtain ⟨near,guest⟩ := (mem_bucket ..).mp em
  obtain ⟨raw,tail⟩ := (mem_bucket ..).mp near
  rw [A.native_raw h] at raw
  exact ⟨guest,tail,(List.mem_filter.mp raw).2⟩

theorem ordinary_ticket_count (x i : Fin b) : (A.ordinaryTickets h x i).length≤C.threshold := by
  by_cases empty : A.ordinaryTickets h x i=[]
  · simp [empty]
  obtain ⟨e,em⟩ := List.exists_mem_of_ne_nil _ empty
  let s := parentOf h.frames e
  have es := ticket_parent_names h.frames ((at_parent_iff h.frames).mpr (rfl : parentOf h.frames e=s))
  have a := A.ordinary_ticket_ends h em
  have ord : s.2∈A.ordinarySites s.1 := of_decide_eq_true a.2.2
  have cap := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).1).2.2
  have nd : (A.ordinaryTickets h x i).Nodup :=
    (((List.nodup_finRange (MultiLeaf.tape h.frames).length).filter _).filter _).filter _
  have sub : A.ordinaryTickets h x i ⊆ atParent h.frames s := by
    intro f fm
    let u := parentOf h.frames f
    have us := ticket_parent_names h.frames ((at_parent_iff h.frames).mpr (rfl : parentOf h.frames f=u))
    have fa := A.ordinary_ticket_ends h fm
    have idx : u.1=s.1 := us.1.symm.trans (fa.1.trans (a.1.symm.trans es.1))
    have loc : parentImage h.frames u=parentImage h.frames s :=
      us.2.symm.trans (fa.2.1.trans (a.2.1.symm.trans es.2))
    apply (at_parent_iff h.frames).mpr
    change u=s
    have live (j : Copy h.frames) :
        (parentOf h.frames j).2∈(h.frames (parentOf h.frames j).1).live := by
      exact (h.frames (MultiLeaf.atCopy h.frames j).1).parentLive _ (MultiLeaf.atCopy_pending h.frames j)
    have ul := live f
    have sl := live e
    change u.2∈(h.frames u.1).live at ul
    change s.2∈(h.frames s.1).live at sl
    rcases u with ⟨j,v⟩
    rcases s with ⟨k,w⟩
    change j=k at idx
    subst j
    have se : v=w := (h.frames k).placed.injectiveOn ul sl loc
    cases se
    rfl
  exact Nat.le_trans (nd.length_le_of_subset sub) ((h.packet_length s).symm ▸ cap)

theorem ordinary_weight_bounds (x i : Fin b) (t0 : 0<exactMean F) :
    0≤A.ordinaryWeight h x i ∧ A.ordinaryWeight h x i≤(C.threshold:Rat)/exactMean F := by
  have p := Rat.le_of_lt (Rat.inv_pos.mpr t0)
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg p,
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (A.ordinary_ticket_count h x i)) p⟩

theorem ordinary_weight_row (x : Fin b) (I : List (Fin b)) (nd : I.Nodup) :
    rowMass I (A.ordinaryWeight h x) =
      (((A.nativeRows h).near x).filter
        (fun e => decide ((MultiLeaf.copies h.frames).left e∈I))).length / exactMean F := by
  have change_weight (i : Fin b) : A.ordinaryWeight h x i =
      (exactMean F)⁻¹*((A.ordinaryTickets h x i).length:Rat) := by
    rw [ordinaryWeight,Rat.div_def,Rat.mul_comm]
  rw [rowMass_congr _ _ _ (fun i _ => change_weight i),rowMass_scale,rowMass_nat]
  rw [show mass I (fun i => (A.ordinaryTickets h x i).length) =
    (((A.nativeRows h).near x).filter
      (fun e => decide ((MultiLeaf.copies h.frames).left e∈I))).length from
    mass_bucket I nd _ _]
  rw [Rat.div_def,Rat.mul_comm]

theorem ordinary_weight_total (x : Fin b) :
    rowMass (List.finRange b) (A.ordinaryWeight h x) =
      ((A.nativeRows h).near x).length / exactMean F := by
  rw [A.ordinary_weight_row h x _ (List.nodup_finRange _)]
  simp [List.filter_eq_self.mpr (fun _ _ => rfl)]

theorem ordinary_weight_conflict (x y : Fin b) :
    conflict E.block.occupied (A.ordinaryWeight h) x y =
      ((A.nativeRows h).blocked x y).length / exactMean F := by
  unfold conflict
  let accept (i : Fin b) := decide (y∈E.block.occupied i)
  have eq := rowMass_filter (List.finRange b) accept (A.ordinaryWeight h x)
  simp only [accept,decide_eq_true_eq] at eq
  rw [←eq,A.ordinary_weight_row h x _ ((List.nodup_finRange _).filter _)]
  unfold TicketRows.blocked
  congr 2
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  change decide (_∈(List.finRange b).filter _) =
    !decide (y∉E.block.occupied ((MultiLeaf.copies h.frames).left e))
  simp

theorem ordinary_nonowner {x i : Fin b} (nz : A.ordinaryWeight h x i≠0) : i∉C.labels.all := by
  have ne : A.ordinaryTickets h x i≠[] := by
    intro no
    exact nz (by simp [ordinaryWeight,no,Rat.div_def,Rat.zero_mul])
  obtain ⟨e,em⟩ := List.exists_mem_of_ne_nil _ ne
  let s := parentOf h.frames e
  have hit := A.ordinary_ticket_ends h em
  have own := ticket_parent_names h.frames ((at_parent_iff h.frames).mpr (rfl : parentOf h.frames e=s))
  have ord : s.2∈A.ordinarySites s.1 := of_decide_eq_true hit.2.2
  have non := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).1).1
  rwa [←hit.1,own.1]

theorem ordinary_weight_guest (i : Fin b) (t0 : 0<exactMean F)
    (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    rowMass (List.finRange b) (fun x => A.ordinaryWeight h x i)≤(11:Rat)/10 := by
  let G := MultiLeaf.copies h.frames
  let L := bucket (A.nativeRows h).raw G.left i
  have bucket_eq (x : Fin b) : A.ordinaryTickets h x i=bucket L G.right x := by
    unfold ordinaryTickets TicketRows.near L bucket
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro t _
    exact Bool.and_comm _ _
  rw [rowMass_congr _ _ _ (fun x _ => show A.ordinaryWeight h x i=
      (exactMean F)⁻¹*((bucket L G.right x).length:Rat) by
        rw [ordinaryWeight,bucket_eq,Rat.div_def,Rat.mul_comm]),rowMass_scale,rowMass_nat,
    mass_bucket _ (List.nodup_finRange _) _ _]
  simp only [List.mem_finRange,decide_true]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  have nd : L.Nodup := ((List.nodup_finRange _).filter _).filter _
  have sub : L⊆bucket (List.finRange (MultiLeaf.tape h.frames).length) G.left i := by
    intro e em
    have a := (mem_bucket ..).mp em
    exact (mem_bucket ..).mpr ⟨List.mem_finRange _,a.2⟩
  have le : L.length≤G.leftDegree i := nd.length_le_of_subset sub
  have c := Rat.natCast_le_natCast.mpr (Nat.le_trans le (show G.leftDegree i≤(F i).size by
    have z := h.guest_stock i
    change G.leftDegree i + _ = _ at z
    omega))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans c upper)
    (Rat.le_of_lt (Rat.inv_pos.mpr t0)))
  rw [←Rat.mul_assoc,Rat.mul_comm (exactMean F)⁻¹ ((101:Rat)/100),Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt t0),Rat.mul_one]
  decide +kernel

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
