module
public import BHPT.SmallCoreFinalTickets

@[expose] public section

/-! Read all three internal Hall statistics on the same final native ledger.
The blocked row tests the actual final core rather than an independent mask. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
open MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {E : Ledger F 3} (h : FullCore E.block)

noncomputable def isOrd (s : Site F) := decide (s.2∈A.ordinarySites s.1)

noncomputable def nativeRows : TicketRows (MultiLeaf.copies h.frames) where
  ordinary e := A.isOrd (parentOf h.frames e)
  permitted i y := decide (y∉E.block.occupied i)
  owner x i := decide (i∈C.owners x)
  sample e := let s := parentOf h.frames e; decide (s.2∈A.goodList s.1)

theorem ordinary_later_id (s : Site F) (ord : A.isOrd s=true) : s.2∈A.laterSites s.1 := by
  have u : s.2∈A.ordinarySites s.1 := of_decide_eq_true ord
  obtain ⟨v,f⟩ := List.mem_filter.mp u
  exact (A.later_site _ _).mpr ⟨v,(of_decide_eq_true (Bool.and_eq_true_iff.mp f).1).2.1⟩

theorem native_raw :
    (A.nativeRows h).raw=(List.finRange (MultiLeaf.tape h.frames).length).filter
      (fun e => A.isOrd (parentOf h.frames e)) := by
  apply List.filter_congr
  intro e _
  let s := parentOf h.frames e
  change (A.isOrd s && !decide (s.2∈A.goodList s.1))=A.isOrd s
  by_cases ord : A.isOrd s=true
  · have dis := ((A.later_site s.1 s.2).mp (A.ordinary_later_id s ord)).2
    have n : s.2∉A.goodList s.1 := fun m => dis (List.mem_filter.mp m).1
    simp [n]
  · simp [Bool.eq_false_iff.mpr ord]

/-- Translating a physical row of the post-sample schedule to the
corresponding original ticket count, with an arbitrary guest test. -/
theorem row_stock (x : Fin b) (g : Fin b→Bool) :
    (((A.nativeRows h).near x).filter (fun e => g ((MultiLeaf.copies h.frames).left e))).length=
      A.goodBook E (A.postTasks ip) (fun s => A.ordinaryFlag s && g s.read.guest) x := by
  let take (s : Site F) := g s.1 && decide ((E.block.placement s.1).image s.2=x) && A.isOrd s
  let L := (A.postTasks ip).map PrefixBills.id
  have cover (e : Copy h.frames) (he : take (parentOf h.frames e)=true) :
      parentOf h.frames e∈L := by
    let s := parentOf h.frames e
    have ord : A.isOrd s=true := (Bool.and_eq_true_iff.mp he).2
    exact List.mem_map.mpr ⟨A.postTask ip s.1 s.2,
      (A.post_task_iff ip _).mpr ⟨s.1,s.2,A.ordinary_later_id s ord,rfl⟩,rfl⟩
  have stock := h.filtered_stock L (A.post_ids ip) take cover
  unfold Internal.TicketRows.near bucket
  rw [A.native_raw, List.filter_filter, List.filter_filter]
  change ((List.finRange (MultiLeaf.tape h.frames).length).filter
    (fun e => take (parentOf h.frames e))).length=_
  rw [stock]
  unfold L mass goodBook
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  let located := decide ((E.block.placement s.read.guest).image s.original=x)
  change (if g s.read.guest && located && A.ordinaryFlag s then tipCount (F s.read.guest) s.original else 0)=
    (if A.ordinaryFlag s && g s.read.guest && A.goodFlagNative s && located then
       tipCount (F s.read.guest) s.original else 0)
  by_cases m : A.ordinaryFlag s=true
  · have u : s.original∈A.ordinarySites s.read.guest := of_decide_eq_true m
    have yes : A.goodFlagNative s=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp u).2).2
    simp [m,yes,Bool.and_comm]
  · simp [Bool.eq_false_iff.mpr m]

theorem native_tail_count (x : Fin b) :
    ((A.nativeRows h).near x).length=A.goodBook E (A.postTasks ip) A.ordinaryFlag x := by
  have h1 := A.row_stock ip h x (fun _ => true)
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at h1
  simpa using h1

theorem native_blocked_count (x y : Fin b) :
    ((A.nativeRows h).blocked x y).length=A.goodBook E (A.postTasks ip)
      (fun s => A.ordinaryFlag s && decide (y∈E.block.occupied s.read.guest)) x := by
  rw [←A.row_stock ip h x (fun i => decide (y∈E.block.occupied i))]
  unfold Internal.TicketRows.blocked
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  change (!decide (y∉E.block.occupied ((MultiLeaf.copies h.frames).left e)))=_
  simp

/-- The true terminal host of every task belongs to its assigned pool.
This uses original-site permanence on the suffix, not just endpoint
membership of the last step. -/
theorem final_pool {p r : Nat} {Q : SampleFactorial.PoolLayout b p} {mode : Mode b}
    {S E : Ledger F r} {L : List (Task F p r)} {xs : List (Fin b)}
    (run : Trace Q mode S L xs E) (s : Task F p r) (listed : s∈L) :
    Q.poolOf ((E.block.placement s.read.guest).image s.original)=s.read.pool := by
  induction run with
  | done => contradiction
  | step S step L ok a _ E tail ih =>
    rcases List.mem_cons.mp listed with same | later
    · subst s
      let seed := (one Q mode S step ok a).recorded
      have atHost := (tail.keeps_original step.read.guest step.original
        (seed.liveHere ▸ List.mem_cons_self)).2.trans seed.newImage
      rw [atHost]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (option_in_mask Q mode S step a.val a.property)).1
    · exact ih later

theorem native_guest_cell_count {Q : SampleFactorial.PoolLayout b 21} {mode : Mode b}
    {S : Ledger F 3} {xs : List (Fin b)}
    (run : Trace Q mode S (A.postTasks ip) xs E) (shape : Q.poolOf=label)
    (i : Fin b) (j : Fin 21) :
    ((A.nativeRows h).guestCell i j).length=
      mass (A.ordinarySites i) (fun u => if ip i u=j then tipCount (F i) u else 0) := by
  let take (s : Site F) := decide (s.1=i ∧ label ((E.block.placement s.1).image s.2)=j) && A.isOrd s
  let name := fun u => (⟨i,u⟩ : Site F)
  let L := (A.ordinarySites i).map name
  have nd : L.Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (eq_of_heq (Sigma.mk.inj eq).2))
      ((SiteInventory.order_distinct (F i) (A.root i) (C.initial.live i)).filter _)
  have cover (e : Copy h.frames) (he : take (parentOf h.frames e)=true) :
      parentOf h.frames e∈L := by
    obtain ⟨same,ord⟩ := Bool.and_eq_true_iff.mp he
    let s := parentOf h.frames e
    have idx : s.1=i := (of_decide_eq_true same).1
    have yes : s.2∈A.ordinarySites s.1 := of_decide_eq_true ord
    change s∈(A.ordinarySites i).map (fun u => (⟨i,u⟩ : Site F))
    rw [←idx]
    exact List.mem_map.mpr ⟨s.2,yes,rfl⟩
  have stock := h.filtered_stock L nd take cover
  unfold Internal.TicketRows.guestCell
  rw [A.native_raw,List.filter_filter]
  change ((List.finRange (MultiLeaf.tape h.frames).length).filter
    (fun e => take (parentOf h.frames e))).length=_
  rw [stock]
  unfold L mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have ord : A.isOrd (name u)=true := decide_eq_true hu
  have pos := final_pool run (A.postTask ip i u)
    ((A.post_task_iff ip _).mpr ⟨i,u,A.ordinary_later_id (name u) ord,rfl⟩)
  rw [shape] at pos
  change label ((E.block.placement i).image u)=ip i u at pos
  change (if decide (i=i ∧ label ((E.block.placement i).image u)=j) && A.isOrd (name u) then
    tipCount (F i) u else 0)=_
  simp [ord,pos]

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
