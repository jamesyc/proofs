module
public import BHPT.SmallCoreCourtTickets

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}

namespace Court
variable (V : Z.Court spare) {E : List (Edge (m+1+p))}


/-- Any previous debit at a primary must be explained by the *same*
original grouping that will supply the remaining leaves. -/
structure Opening (E : List (Edge (m+1+p))) : Prop where
  clean : E.Nodup
  trace : ∀ x∈excluded F m D,∀ y,
    Orientation.name (activeHost p x,y)∈E.map Subtype.val →
      Orientation.name (activeHost p x,y)∈(V.groups.flatMap LeafGroup.old).map Subtype.val

theorem hit_row {x : Fin (m+1)} (xm : x∈excluded F m D) {y : Fin (m+1+p)}
    (hit : Orientation.name (activeHost p x,y)∈(V.groups.flatMap LeafGroup.old).map Subtype.val) :
    ∃ c∈V.batch x,y∈c.group.poses := by
  rw [List.map_flatMap] at hit
  obtain ⟨a,am,edge⟩ := List.mem_flatMap.mp hit
  obtain ⟨atX,atY⟩ := a.old_contact edge
  rcases List.mem_append.mp am with crown|side
  · obtain ⟨c,cm,rfl⟩ := List.mem_map.mp crown
    exact ⟨c,List.mem_filter.mpr ⟨cm,decide_eq_true (c.primary_unique xm atX)⟩,atY⟩
  · exact False.elim (V.off a side _ atX (List.mem_map.mpr ⟨x,xm,rfl⟩))

theorem recorded {x : Fin (m+1)} {y : Fin (m+1+p)} (yf : y∈Z.fringeLabels)
    (ne : y≠activeHost p x) (c : Z.Crown spare) (cm : c∈V.batch x)
    (ym : y∈c.group.poses) : y∈V.skips x := by
  have key : c.key=x := of_decide_eq_true (List.mem_filter.mp cm).2
  rcases c.region _ ym with a|b|d
  · exact False.elim (ne (a.trans (congrArg (activeHost p) key)))
  · refine List.mem_filter.mpr ⟨b,decide_eq_true (List.mem_flatMap.mpr
      ⟨c,cm,List.mem_filter.mpr ⟨ym,decide_eq_true b⟩⟩)⟩
  · exact False.elim (Z.reg_off_fringe d yf)

theorem skip_old (A : V.Opening E) (x : Fin (m+1)) (xm : x∈excluded F m D)
    (y : Fin (m+1+p)) (yf : y∈Z.fringeLabels)
    (hit : Orientation.name (activeHost p x,y)∈E.map Subtype.val) :
    y∈V.skips x := by
  obtain ⟨c,cm,ym⟩ := V.hit_row xm (A.trace _ xm _ hit)
  apply V.recorded yf _ c cm ym
  intro eq
  subst y
  obtain ⟨d,_,e⟩ := List.mem_map.mp hit
  simp only [Orientation.name,Nat.le_refl,ite_true] at e
  exact Edge.low_ne_high d ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)

theorem old_charge (A : V.Opening E) {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (targetsInto E Z.regLabels (activeHost p x)).length≤((V.batch x).flatMap Crown.bans).length := by
  apply List.Nodup.length_le_of_subset ((debit_targets_nodup A.clean _).filter _)
  intro y ym
  obtain ⟨hit,r⟩ := target_iff.mp ym
  obtain ⟨c,cm,yc⟩ := V.hit_row xm (A.trace _ xm _ hit)
  exact List.mem_flatMap.mpr ⟨c,cm,List.mem_filter.mpr ⟨yc,decide_eq_true r⟩⟩

theorem fringe_free (q : binQuota n F m D) {x : Fin (m+1)} (xm : x∈excluded F m D)
    {i : Fin V.groups.length} (hit : activeHost p x∈placedTargets V.frames i)
    {y : Fin (m+1+p)} (ym : y∈Z.paymentHeads q x (V.skips x)) :
    y∉placedTargets V.frames i := by
  obtain ⟨ix,key,g⟩ := V.find xm _ hit
  obtain ⟨yf,ne,no⟩ := Z.payment_heads_valid q xm (V.skips_donor _) ym
  intro old
  change y∈(V.groups.get i).poses at old
  rw [g] at old
  exact no (V.recorded yf ne _ (List.mem_filter.mpr ⟨List.getElem_mem _,decide_eq_true key⟩) old)

theorem paid_total (A : V.Opening E) (input : SortedInput F n m) (host : m+1+p=2*n+1)
    (q : binQuota n F m D) {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (pendingAt V.frames [] (activeHost p x)).length ≤
    (Z.paymentHeads q x (V.skips x)).length+(liveHeads E Z.regLabels (activeHost p x)).length := by
  have quota := q.enforces ((Edge.graphComplete _).induce (excluded F m D)).nodup x
  have count := Z.payment_count q xm (V.skips_distinct x) (V.skips_donor x)
  have total := Z.regular_cover_count.trans host
  have loadBound := (input.band x).2
  have bal := V.balance x
  have charge := V.old_charge A xm
  have eq := live_heads_length E Z.regLabels (activeHost p x) A.clean
    (Z.block_labels_nd (List.nodup_finRange _))
  rw [V.stock_count xm]
  omega

theorem paid_solo (A : V.Opening E) (input : SortedInput F n m) (host : m+1+p=2*n+1)
    (thin : 100*Z.fringeLabels.length≤n) (ss : 10*spare≤n)
    {x : Fin (m+1)} (xm : x∈excluded F m D) :
    n≤(liveHeads E Z.regLabels (activeHost p x)).length := by
  have charge := Nat.le_trans (V.old_charge A xm) (V.ban_cap input x)
  have total := Z.regular_cover_count.trans host
  have eq := live_heads_length E Z.regLabels (activeHost p x) A.clean
    (Z.block_labels_nd (List.nodup_finRange _))
  omega

end Court
end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Regular.Layout.NativeLowPhases
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Assisted
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {H : Graph (m+1+p)} {B : PhysicalOrdinaryInput U H}
  {cut giantThreshold ordinaryThreshold : Nat} {E : List (Edge (m+1+p))}
  {zone : List (Fin (m+1+p))}
  (A : Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone)


theorem seat_opening (V : Z.Court spare) (ez : zone⊆Z.exceptionalLabels)
    (old : (A.specialBase.map Subtype.val).Perm ((V.groups.flatMap LeafGroup.old).map Subtype.val)) :
    V.Opening A.paid := by
  refine ⟨A.paid_nodup,?_⟩
  intro x xm y hit
  have xp := show activeHost p x ∈ primaryLabels (sort_family U.regular) m p D from
    List.mem_map.mpr ⟨x,xm,rfl⟩
  rw [paid,List.map_append,List.mem_append] at hit
  have flag := hit.resolve_right (A.primary_ordinary_free ez xp y)
  rw [A.early_eq,List.map_append,List.mem_append] at flag
  apply old.mem_iff.mp
  refine flag.resolve_left (fun internal => ?_)
  obtain ⟨B,bm,u,um,_,_,ux,_⟩ := Z.internal_support
    (Z.hit_internal_name (List.map_subset _ Z.fringe_internal_sub internal))
  have eq : u=x := Fin.ext (congrArg (fun a : Fin (m+1+p) => a.val) ux)
  have pre : u∈Z.chosen.donors.flatten++Z.chosen.regular.flatten := by
    have h := List.mem_flatten_of_mem bm um
    rw [List.flatten_append] at h
    exact h
  exact (List.nodup_append.mp (Z.original_labels.nodup_iff.mpr
    (List.nodup_finRange _))).2.2 x xm u (List.mem_append_left _ pre) eq.symm

end BHPT.SmallCore.Regular.Layout.NativeLowPhases
