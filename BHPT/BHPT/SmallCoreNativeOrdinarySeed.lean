module
public import BHPT.SmallCoreNativeOrdinaryZone
public import BHPT.SmallCoreOrdinaryWholePhase

@[expose] public section

namespace BHPT.SmallCore
open Regular SlotJoin

namespace RawLedger
variable {F : Family g} {n spare T₀ T : Nat} {ε : Rat} (U : RawLedger F n spare T₀ T ε)

def ordinarySite (i : Fin U.ordinaryCount) (x : Fin (U.ordinary i).order) :
    Fin (U.unrestricted (U.ordinaryTag i)).order :=
  Fin.cast (congrArg Tree.order (U.unrestricted_ordinary i).symm) x

theorem ordinarySite_inj (i : Fin U.ordinaryCount) {x y : Fin (U.ordinary i).order}
    (eq : U.ordinarySite i x=U.ordinarySite i y) : x=y :=
  Fin.ext (congrArg (fun a : Fin (U.unrestricted (U.ordinaryTag i)).order => a.val) eq)

theorem ordinarySite_adj (i : Fin U.ordinaryCount) {x y : Fin (U.ordinary i).order}
    (edge : (U.ordinary i).graph.Adj x y) :
    (U.unrestricted (U.ordinaryTag i)).graph.Adj (U.ordinarySite i x) (U.ordinarySite i y) := by
  have transport {A B : Tree} (eq : A=B) {a b : Fin B.order} (h : B.graph.Adj a b) :
      A.graph.Adj (Fin.cast (congrArg Tree.order eq.symm) a)
        (Fin.cast (congrArg Tree.order eq.symm) b) := by cases eq; exact h
  exact transport (U.unrestricted_ordinary i) edge

theorem ordinarySite_degree (i : Fin U.ordinaryCount) (x : Fin (U.ordinary i).order) :
    (U.unrestricted (U.ordinaryTag i)).graph.degree (U.ordinarySite i x)=(U.ordinary i).graph.degree x := by
  have transport {A B : Tree} (eq : A=B) (a : Fin B.order) :
      A.graph.degree (Fin.cast (congrArg Tree.order eq.symm) a)=B.graph.degree a := by
    cases eq; rfl
  exact transport (U.unrestricted_ordinary i) x

def ordinaryHighSite (cut : Nat) (i : Fin U.ordinaryCount) (x : Fin (U.ordinary i).order)
    (high : cut<(U.ordinary i).graph.degree x) :
    {v // v∈highSites U.unrestricted cut (keepNonpivot U.unrestricted U.unrestrictedPivot)} := by
  refine ⟨⟨U.ordinaryTag i,U.ordinarySite i x⟩,(mem_highSites _ _ _ _).mpr ⟨?_,?_⟩⟩
  · exact U.ordinarySite_degree i x ▸ high
  · simp [keepNonpivot,U.unrestricted_no_ordinary_pivot i]

end RawLedger

namespace Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family g} {n spare T₀ T e : Nat} {U : RawLedger F n spare T₀ T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {cut threshold : Nat} {E : List (Edge (m+1+p))} {reserved : List (Fin (m+1+p))}
  (A : Z.NativeGiantRound U C cut threshold E reserved)
  {i : Fin U.ordinaryCount} {K r : Nat} {S : OrdinarySlots (U.ordinary i) K r}
  (P : S.SourcePlan cut) (lane : Fin U.ordinaryCount→Fin (m+1+p))

noncomputable def NativeGiantRound.ordinarySeedImage (x : Fin (U.ordinary i).order) :
    Fin (m+1+p) := by
  classical
  exact if hx : x∈P.high then A.high.donor.image (U.ordinaryHighSite cut i x (P.validHigh x hx))
    else lane i

theorem NativeGiantRound.ordinary_seed_low {x : Fin (U.ordinary i).order} (seen : x∈P.done) :
    A.ordinarySeedImage P lane x=lane i := by
  classical
  have vl := P.validLow x (List.mem_append_left _ seen)
  have no : x∉P.high := fun m => (Nat.not_lt_of_ge vl) (P.validHigh x m)
  simp [NativeGiantRound.ordinarySeedImage,no]

theorem NativeGiantRound.ordinary_seed_high {x : Fin (U.ordinary i).order} (seen : x∈P.high) :
    A.ordinarySeedImage P lane x=A.high.donor.image (U.ordinaryHighSite cut i x (P.validHigh x seen)) := by
  classical
  simp [NativeGiantRound.ordinarySeedImage,seen]

private theorem done_unique (x y : Fin (U.ordinary i).order) (hx : x∈P.done) (hy : y∈P.done) : x=y := by
  rcases P.seed_shape with ⟨empty,_⟩|one
  · exact False.elim (List.not_mem_nil (empty ▸ hx))
  · exact (List.mem_singleton.mp (one ▸ hx)).trans (List.mem_singleton.mp (one ▸ hy)).symm

theorem NativeGiantRound.ordinary_high_contacts
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x : Fin (U.ordinary i).order} (xh : x∈P.high) {a : Fin (m+1+p)} (ar : a∈Z.regLabels) :
    (Z.ordinaryStock C A.settled.ledger).Adj a (A.ordinarySeedImage P lane x) := by
  rw [A.ordinary_seed_high P lane xh]
  exact giant_to_ordinary_high_fresh A.settled
    (Z.giant_fringe_base_ends _ _ run A.pivot_in_fringe _) (U.ordinaryTag_not_giant i) _ rfl a ar

theorem NativeGiantRound.ordinary_high_adjacent
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x y : Fin (U.ordinary i).order} (xh : x∈P.high) (yh : y∈P.high)
    (edge : (U.ordinary i).graph.Adj x y) :
    (Z.ordinaryStock C A.settled.ledger).Adj (A.ordinarySeedImage P lane x)
      (A.ordinarySeedImage P lane y) := by
  rw [A.ordinary_seed_high P lane xh,A.ordinary_seed_high P lane yh]
  let i₀ := U.ordinaryTag i
  let v := U.ordinarySite i x
  let w := U.ordinarySite i y
  let fx := U.ordinaryHighSite cut i x (P.validHigh x xh)
  let fy := U.ordinaryHighSite cut i y (P.validHigh y yh)
  have hv : v∈seedLive U.unrestricted cut U.unrestrictedPivot i₀ :=
    (mem_seed_live _ _).mpr (.inr fx.property)
  have hw : w∈seedLive U.unrestricted cut U.unrestrictedPivot i₀ :=
    (mem_seed_live _ _).mpr (.inr fy.property)
  let f := Z.completeHighSeed A.high giantSeedDefault i₀
  have fv : f.image v=A.high.donor.image fx :=
    A.high.seed_at_high giantSeedDefault fx.property
  have fw : f.image w=A.high.donor.image fy :=
    A.high.seed_at_high giantSeedDefault fy.property
  have already : (Z.ordinaryStock C A.settled.ledger).Adj (f.image v) (f.image w) := by
    -- The original induced edge, mapped by f, is in the still-unpaid seed bill.
    obtain ⟨s,sm,ways⟩ := U.ordinarySite_adj i edge
    let d : PartialEmbedding.OwnedSource (U.unrestricted i₀).graph
        (seedLive U.unrestricted cut U.unrestrictedPivot i₀) (fun _ => true) :=
      ⟨s,PartialEmbedding.mem_ownedSource.mpr ⟨sm,
        (ways.elim (fun h => h.1 ▸ hv) (fun h => h.2 ▸ hw)),
        (ways.elim (fun h => h.2 ▸ hw) (fun h => h.1 ▸ hv)),rfl⟩⟩
    have used : f.transport d∈Z.fixedSeedBill A.high giantSeedDefault i₀ :=
      List.mem_map.mpr ⟨d,List.mem_attach _ _,rfl⟩
    have stock := A.ordinary_seed_edges run i used
    refine ⟨f.transport d,stock,?_⟩
    rcases f.transport_ends d with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases ways with ⟨u,t⟩|⟨u,t⟩
    · exact .inl ⟨(congrArg f.image u).trans a.symm,(congrArg f.image t).trans b.symm⟩
    · exact .inr ⟨(congrArg f.image u).trans b.symm,(congrArg f.image t).trans a.symm⟩
    · exact .inr ⟨(congrArg f.image u).trans a.symm,(congrArg f.image t).trans b.symm⟩
    · exact .inl ⟨(congrArg f.image u).trans b.symm,(congrArg f.image t).trans a.symm⟩
  exact fv ▸ fw ▸ already

noncomputable def NativeGiantRound.ordinary_seed_ready
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (laneRegular : ∀ j,lane j∈Z.regLabels)
    {zone : List (Fin (m+1+p))} (hz : zone⊆Z.exceptionalLabels) :
    Z.OrdinarySeed C U P A.settled.ledger zone := by
  have lo (x : Fin (U.ordinary i).order) (m : x∈P.done) :
      A.ordinarySeedImage P lane x∈Z.regLabels := by
    rw [A.ordinary_seed_low P lane m]
    exact laneRegular i
  have hi (x : Fin (U.ordinary i).order) (m : x∈P.high) :
      A.ordinarySeedImage P lane x∈Z.highLabels := by
    rw [A.ordinary_seed_high P lane m]
    exact A.high.donor.in_union _
  have hiFringe (x : Fin (U.ordinary i).order) (m : x∈P.high) :
      A.ordinarySeedImage P lane x∈Z.fringeLabels :=
    (Hall.mem_without.mp (Z.donor_sub_outer
      ((List.mem_append.mp (hi x m)).elim (fun v => Z.donor0_sub v) (fun v => Z.donor1_sub v)))).1
  let f : PartialEmbedding (U.ordinary i).graph (Z.ordinaryStock C A.settled.ledger)
      (P.done++P.high) := {
    image := A.ordinarySeedImage P lane
    injectiveOn := by
      intro x y xm ym eq
      rcases List.mem_append.mp xm with xl|xh <;> rcases List.mem_append.mp ym with yl|yh
      · exact done_unique P x y xl yl
      · obtain ⟨j,_,u,ux⟩ := Z.block_labels_mem.mp (lo x xl)
        exact False.elim (Z.reg_addr_fringe j u ((ux.trans eq).symm ▸ hiFringe y yh))
      · obtain ⟨j,_,u,uy⟩ := Z.block_labels_mem.mp (lo y yl)
        exact False.elim (Z.reg_addr_fringe j u ((uy.trans eq.symm).symm ▸ hiFringe x xh))
      · rw [A.ordinary_seed_high P lane xh,A.ordinary_seed_high P lane yh] at eq
        have h := congrArg Subtype.val (A.high.donor.injective eq)
        exact U.ordinarySite_inj i (eq_of_heq (Sigma.mk.inj h).2)
    adjacent := by
      intro x y xm ym edge
      rcases List.mem_append.mp xm with xl|xh <;> rcases List.mem_append.mp ym with yl|yh
      · exact False.elim ((U.ordinary i).graph.adj_irrefl x ((done_unique P x y xl yl).symm ▸ edge))
      · exact A.ordinary_high_contacts P lane run yh (lo x xl)
      · exact Graph.adj_symm _ (A.ordinary_high_contacts P lane run xh (lo y yl))
      · exact A.ordinary_high_adjacent P lane run xh yh edge }
  refine ⟨f,lo,fun x xm => ⟨hiFringe x xm,fun m => Z.exceptional_outside_high (hz m) (hi x xm)⟩,
    (fun _ h _ xm => A.ordinary_high_contacts P lane run xm h),?_⟩
  intro x xm y ym
  rcases List.mem_append.mp xm with ld|hd
  · exact Z.exceptional_to_regular_available A.high giantSeedDefault A.pivot_in_fringe A.settled
      run (hz ym) (lo x ld)
  · exact Graph.adj_symm _ (Z.exceptional_to_high_available A.high giantSeedDefault A.pivot_in_fringe
      A.settled run (hi x hd) (hz ym))

end Regular.Layout
end BHPT.SmallCore
