module
public import BHPT.AtomActualHubsCochoice

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {v g : Nat}

theorem pin_name_of_line {a b : PinName v g} (eq : pinLine a=pinLine b) : a=b := by
  have g := congrArg lineSourceKey eq
  have z := congrArg (fun e => literalPort (right e)) eq
  change literalPort (right (pinLine a))=literalPort (right (pinLine b)) at z
  rw [pin_line_source,pin_line_source] at g
  rw [literal_right,literal_right] at z
  obtain ⟨ag,ah⟩ := Prod.mk.inj (Option.some.inj g)
  have t := (Prod.mk.inj (Sum.inr.inj z)).2
  cases a
  cases b
  cases ag
  cases ah
  cases t
  rfl

noncomputable def nativeHubSelectedCopies (B : NativeBank v g) (n d : Nat)
    (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (h : HubPlacement v g) : List (Fin (B.prepared n keep).colored.length) :=
  (markCopies (fun i => (B.prepared n keep).colored[i.val].1) (rosterHubTest h)).filter
    (executePlan (B.prepared n keep).plan (readPlan ω) d).mask

theorem native_hub_selected_copies_length (B : NativeBank v g) (n d : Nat)
    (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (h : HubPlacement v g) :
    (nativeHubSelectedCopies B n d keep ω h).length=B.selectedHubCount n d keep (rosterHubTest h) ω := by
  simp only [nativeHubSelectedCopies,PinBank.selectedHubCount,count]

theorem native_hub_selected_copies_nodup (B : NativeBank v g) (n d : Nat)
    (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (h : HubPlacement v g) : (nativeHubSelectedCopies B n d keep ω h).Nodup :=
  ((List.nodup_finRange _).filter _).filter _

structure ActualHubAllocation (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool) where
  assigned : (h : {h : HubPlacement v g // h∈H})→Fin h.val.pins→PinName v g
  host : ∀ h j,(assigned h j).host=h.val.site
  guest : ∀ h j,(assigned h j).guest=h.val.guest
  guard : ∀ h j,M h.val (assigned h j).tip=true
  edge_free : ∀ h₁ h₂ j₁ j₂,h₁.val≠h₂.val ∨ j₁.val≠j₂.val→
    (assigned h₁ j₁).edge≠(assigned h₂ j₂).edge
  slot_free : ∀ h₁ h₂ j₁ j₂,h₁.val≠h₂.val ∨ j₁.val≠j₂.val→
    ¬sameSlot (assigned h₁ j₁) (assigned h₂ j₂)

/-- Any separate without-replacement choice within the actual
hub fibres rejoins without collision. It is not necessary to
claim independent exposure of the two ends of a pin entry. -/
noncomputable def rejoin_chosen_hub_copies (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (nd : (H.map hubKey).Nodup)
    (B : NativeBank v g) (names : B.named (rosterHome H))
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (n d : Nat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (chosen : (h : {h : HubPlacement v g // h∈H})→Fin h.val.pins→Fin (B.prepared n keep).colored.length)
    (member : ∀ h j,chosen h j∈nativeHubSelectedCopies B n d keep ω h.val)
    (local_inj : ∀ h {j q},chosen h j=chosen h q→j=q) : ActualHubAllocation H M := by
  let P := B.prepared n keep
  let E := executePlan P.plan (readPlan ω) d
  let name := B.fiberName (rosterHome H) names n keep
  have L (k) : P.colored[k.val].1=pinLine (name k) := B.fiber_name_line (rosterHome H) names n keep k
  have live (h j) : E.mask (chosen h j)=true := (List.mem_filter.mp (member h j)).2
  have source (h j) : hubKey h.val=((name (chosen h j)).guest,(name (chosen h j)).host) := by
    have p := (List.mem_filter.mp (List.mem_filter.mp (member h j)).1).2
    change rosterHubTest h.val P.colored[(chosen h j).val].1=true at p
    rw [L] at p
    simp only [rosterHubTest,pin_line_source,decide_eq_true_eq,Option.some.injEq] at p
    exact p.symm
  have separate (h₁ h₂ j₁ j₂)
      (differ : h₁.val≠h₂.val ∨ j₁.val≠j₂.val) : chosen h₁ j₁≠chosen h₂ j₂ := by
    intro eq
    have g₁ := source h₁ j₁
    have g₂ := source h₂ j₂
    rw [eq] at g₁
    have hh := roster_key_reflect H nd h₁.property h₂.property (g₁.trans g₂.symm)
    have ee : h₁=h₂ := Subtype.ext hh
    subst h₂
    have jj := local_inj h₁ eq
    exact differ.elim (fun f => f rfl) (fun f => f (congrArg Fin.val jj))
  refine ⟨fun h j => name (chosen h j),?_,?_,?_,?_,?_⟩
  · intro h j
    exact (Prod.mk.inj (source h j)).2.symm
  · intro h j
    exact (Prod.mk.inj (source h j)).1.symm
  · intro h j
    have f := Eq.mp (congrArg (fun L => P.colored[(chosen h j).val].1∈L) lines)
      (B.colored_source n keep (chosen h j))
    obtain ⟨a,am,ae⟩ := List.mem_map.mp f
    have eq := pin_name_of_line (ae.trans (L (chosen h j)))
    have ah : a.hub=h.val := by
      have m := (mem_roster_pins.mp am).1
      have eg : hubKey a.hub=((name (chosen h j)).guest,(name (chosen h j)).host) :=
        congrArg (fun p : PinName v g => (p.guest,p.host)) eq
      exact roster_key_reflect H nd m h.property (eg.trans (source h j).symm)
    have atip := congrArg PinName.tip eq
    have cap := (mem_roster_pins.mp am).2
    rwa [ah,show a.tip=(name (chosen h j)).tip from atip] at cap
  · intro h₁ h₂ j₁ j₂ differ clash
    have m : (P.colored[(chosen h₁ j₁).val].1).1=(P.colored[(chosen h₂ j₂).val].1).1 := by
      rw [L,L]
      apply Fin.ext
      simp only [pinLine,indexIn,clash]
    exact E.true_disjoint ⟨separate h₁ h₂ j₁ j₂ differ,.inl m⟩ (live h₁ j₁) (live h₂ j₂)
  · intro h₁ h₂ j₁ j₂ differ clash
    have m : (P.colored[(chosen h₁ j₁).val].1).2=(P.colored[(chosen h₂ j₂).val].1).2 := by
      rw [L,L]
      apply Fin.ext
      simp only [pinLine,indexIn,clash.1,clash.2]
    exact E.true_disjoint ⟨separate h₁ h₂ j₁ j₂ differ,.inr m⟩ (live h₁ j₁) (live h₂ j₂)

theorem chosen_hub_copies_with_provenance (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (nd : (H.map hubKey).Nodup)
    (B : NativeBank v g) (names : B.named (rosterHome H))
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (n d : Nat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (enough : ∀ h∈H,h.pins≤B.selectedHubCount n d keep (rosterHubTest h) ω) :
    ∃ A : ActualHubAllocation H M,∀ h j,∃ k∈nativeHubSelectedCopies B n d keep ω h.val,
      A.assigned h j=B.fiberName (rosterHome H) names n keep k := by
  let L := nativeHubSelectedCopies B n d keep ω
  have f (h : {h : HubPlacement v g // h∈H}) : h.val.pins≤(L h.val).length := by
    rw [native_hub_selected_copies_length]
    exact enough h.val h.property
  let assign (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :=
    (L h.val)[j.val]'(Nat.lt_of_lt_of_le j.isLt (f h))
  have mem (h j) : assign h j∈nativeHubSelectedCopies B n d keep ω h.val := List.getElem_mem _
  have inj (h) {j k} (e : assign h j=assign h k) : j=k :=
    Fin.ext ((native_hub_selected_copies_nodup B n d keep ω h.val).getElem_inj.mp e)
  exact ⟨rejoin_chosen_hub_copies H M nd B names lines n d keep ω assign mem inj,
    fun h j => ⟨assign h j,mem h j,rfl⟩⟩

theorem chosen_hub_copies_pay_roster (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (nd : (H.map hubKey).Nodup)
    (B : NativeBank v g) (names : B.named (rosterHome H))
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (n d : Nat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (enough : ∀ h∈H,h.pins≤B.selectedHubCount n d keep (rosterHubTest h) ω) :
    Nonempty (ActualHubAllocation H M) :=
  (chosen_hub_copies_with_provenance H M nd B names lines n d keep ω enough).elim
    (fun A _ => ⟨A⟩)

end BHPT.AtomPrep.PinMerge
