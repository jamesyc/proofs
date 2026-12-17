module
public import BHPT.SmallCoreDiffuseCrossings
public import BHPT.SmallCoreDiffuseHostPairsLower

@[expose] public section

/-! Simultaneous tiny-regime internal payment: use one compiled continuation
to read all Hall rows and the prefix expansion. The retained edge stock is
the exact complement of the original core edges, not an abstract graph
with a similar density. -/
namespace BHPT.SmallCore.DiffuseOwner
open BlockEligibility Chronology Internal SampleFactorial.Tickets

namespace FullCore
variable {F : Family b} {E : State F} (h : FullCore E)

noncomputable def openGraph : Graph b :=
  ⟨(Edge.graphComplete b).edges.filter (fun e => decide (e.val∉MultiLeaf.oldNames h.frames)),
    (Edge.graphComplete b).nodup.filter _⟩

private theorem names_nodup (G : Graph b) : (G.edges.map Subtype.val).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (Subtype.ext eq)) G.nodup

theorem physical_partition (reserved : E.Reserved) (unique : E.DistinctOriginal) :
    (MultiLeaf.oldNames h.frames ++ h.openGraph.edges.map Subtype.val).Perm
      ((Edge.graphComplete b).edges.map Subtype.val) := by
  have old := E.original_frame_core_distinct h.root h.anchor h.branch unique
  have both : (MultiLeaf.oldNames h.frames ++ h.openGraph.edges.map Subtype.val).Nodup := by
    refine List.nodup_append.mpr ⟨old,names_nodup _,?_⟩
    intro a ma c mc
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp mc
    have no : e.val∉MultiLeaf.oldNames h.frames := of_decide_eq_true (List.mem_filter.mp em).2
    exact fun eq => no (eq ▸ ma)
  apply (List.perm_ext_iff_of_nodup both (names_nodup _)).mpr
  intro a
  rw [List.mem_append]
  constructor
  · rintro (m|m)
    · obtain ⟨e,_,eq⟩ := E.original_frame_core_reserved h.root h.anchor h.branch reserved a m
      exact List.mem_map.mpr ⟨e,Edge.mem_complete e,eq⟩
    · obtain ⟨e,em,eq⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨e,(List.mem_filter.mp em).1,eq⟩
  · intro ma
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp ma
    by_cases old : e.val∈MultiLeaf.oldNames h.frames
    · exact Or.inl old
    · exact Or.inr (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨em,decide_eq_true old⟩,rfl⟩)

end FullCore

namespace SampleSchedule.Plan
open Nibble SafePairs SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

structure InternalPaid {E : Ledger F 3} (h : FullCore E.block)
    (paid : List (Copy h.frames × Fin b)) : Prop where
  serial : (A.nativeRows h).Serial (incoming h.openGraph) (List.finRange b) [] paid
  partition : (MultiLeaf.oldNames h.frames ++
    (TicketRows.native_edges h.openGraph serial).map Subtype.val).Perm
      ((Edge.graphComplete b).edges.map Subtype.val)
  unique : (paid.map Prod.fst).Nodup
  clear : ∀ e∈paid.map Prod.fst,(A.nativeRows h).sample e=false
  expansion : (residualGraph h.frames (paid.map Prod.fst)).BalancedExpansion
    ((1:Rat)/5*sampleAlpha*exactMean F)

structure OrdinaryBands (H : TiltFamily b) (z : Rat) (E : Ledger F 3) : Prop where
  lower : ∀ x : Fin b,(H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z)*exactMean F<
    (A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat)
  higher : ∀ x : Fin b,(A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat)<
    (H.weight x*A.ordinaryCellMean ip (label x)+12500*outlierScale R+z)*exactMean F

theorem compiled_native_internal_payment_bands
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (d : Nat) (d0 : 0<d)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked
      sigma (slack (cellSize b j) d) mask)
    (small : ∀ j,slack (cellSize b j) d≤outlierScale R*(cellSize b j:Rat))
    (room : ∀ j,(44:Rat)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R)*(cellSize b j:Rat))
    (acc : 2904*((d:Rat)⁻¹)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R))
    (joint : ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean ip j ∧
      A.ordinaryMean ip j≤(11:Rat)/10*exactMean F ∧
      ∀ i,(mass (A.ordinarySites i) (fun u => if ip i u=j then tipCount (F i) u else 0):Rat)
        ≤(49:Rat)/1000*exactMean F)
    (within : (b:Rat)≤(5:Rat)/100*exactMean F)
    (ρ0 : 0<ρ)
    (expand : ∀ I Y : List (Fin b), I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
        (SampleFactorial.originalHits (A.scaledReads ρ0) st I (SampleFactorial.complementary Y)).sum)
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B)
    (N K : Nat) (z : Rat) (z0 : 0<z) (zsmall : z≤(1:Rat)/1000)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (many : (4:Rat)*((b+b+b*b:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      Trace (postLayout b large mask) (.owners C.owners)
        (A.carriedLedger ip X) (A.postTasks ip) word (D.walk.realized word) ∧
      A.OrdinaryBands ip H z (D.walk.realized word) ∧
      ∃ h : FullCore (D.walk.realized word).block,∃ paid,A.InternalPaid h paid := by
  have z1 : z≤1 := Rat.le_trans zsmall (by decide +kernel)
  obtain ⟨word,reach,safe,finish,lo,top,hi⟩ := A.compiled_native_no_stop_host_pair_bands ip large mask
    sample dummy H t0 T0 big ρtiny sizes upper two core tip initialBad micro d d0 check small room acc
    (fun j => (joint j).2.1) D B B0 fit N K z z0 z1 size tiny many
  let E := D.walk.realized word
  let h : FullCore E.block := ⟨sizes,finish⟩
  let e := A.nativeHostTest t0 B B0 fit dummy
  have post := Program.used_if_not_stopped (D.walk.reached_paid word reach B0 e.read e.bounded).forget safe
  refine ⟨word,reach,safe,post,⟨lo,top⟩,h,?_⟩
  have loads (y x : Fin b) (_ : x∈incoming h.openGraph y) :
      (90:Rat)/100*exactMean F≤((A.nativeRows h).near x).length := by
    rw [A.native_tail_count ip h x]
    exact A.native_host_lower_paper ip H E x z t0 big zsmall (joint _).1 (lo x)
  have blocks (y x : Fin b) (xm : x∈incoming h.openGraph y) :
      (((A.nativeRows h).blocked x y).length:Rat)≤(10:Rat)/100*exactMean F := by
    rw [A.native_blocked_count ip h x y]
    have ne := Graph.adj_ne ((incoming_iff _ y x).mp xm).1
    have bound := A.tiny_ordinary_no_exceptional ip E x y z t0
      (Rat.le_trans zsmall (by decide +kernel)) (hi x y ne)
    rw [show (10:Rat)/100=(1:Rat)/10 by decide +kernel]
    exact Rat.le_of_lt (Rat.not_le.mp bound)
  have cells (i : Fin b) (j : Fin 21) :
      (((A.nativeRows h).guestCell i j).length:Rat)≤(49:Rat)/1000*exactMean F := by
    rw [A.native_guest_cell_count ip h post rfl i j]
    exact (joint j).2.2 i
  obtain ⟨paid,serial,cover,nd,clear⟩ := (A.nativeRows h).all_ordinary_internal h.openGraph
    (exactMean F) t0 within loads blocks cells
  have unmoved (e : Copy h.frames) (m : e∈paid.map Prod.fst) : (A.nativeRows h).sample e=false := by
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp m
    exact clear v vm
  obtain ⟨xr,xu⟩ := sample.paid_originals (C.labels.initial_reserved C.design C.supply)
    (C.labels.initial_distinct_original C.design C.supply)
  obtain ⟨er,eu⟩ := post.paid_originals xr xu
  exact ⟨paid,serial,((cover.map Subtype.val).append_left _).trans (h.physical_partition er eu),nd,
    unmoved,A.native_residual_expansion h t0 ρ0 (Rat.le_trans ρtiny (by decide +kernel))
      tip sample post.keeps_original expand _ unmoved⟩

theorem compiled_native_internal_payment
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (d : Nat) (d0 : 0<d)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked
      sigma (slack (cellSize b j) d) mask)
    (small : ∀ j,slack (cellSize b j) d≤outlierScale R*(cellSize b j:Rat))
    (room : ∀ j,(44:Rat)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R)*(cellSize b j:Rat))
    (acc : 2904*((d:Rat)⁻¹)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R))
    (joint : ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean ip j ∧
      A.ordinaryMean ip j≤(11:Rat)/10*exactMean F ∧
      ∀ i,(mass (A.ordinarySites i) (fun u => if ip i u=j then tipCount (F i) u else 0):Rat)
        ≤(49:Rat)/1000*exactMean F)
    (within : (b:Rat)≤(5:Rat)/100*exactMean F)
    (ρ0 : 0<ρ)
    (expand : ∀ I Y : List (Fin b), I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
        (SampleFactorial.originalHits (A.scaledReads ρ0) st I (SampleFactorial.complementary Y)).sum)
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B)
    (N K : Nat) (z : Rat) (z0 : 0<z) (zsmall : z≤(1:Rat)/1000)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (many : (4:Rat)*((b+b+b*b:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      Trace (postLayout b large mask) (.owners C.owners)
        (A.carriedLedger ip X) (A.postTasks ip) word (D.walk.realized word) ∧
      ∃ h : FullCore (D.walk.realized word).block,∃ paid,A.InternalPaid h paid := by

  obtain ⟨word,reach,safe,post,_,pay⟩ := A.compiled_native_internal_payment_bands ip large mask
    sample dummy H t0 T0 big ρtiny sizes upper two core tip initialBad micro d d0 check small room acc
    joint within ρ0 expand D B B0 fit N K z z0 zsmall size tiny many
  exact ⟨word,reach,safe,post,pay⟩

end SampleSchedule.Plan
end BHPT.SmallCore.DiffuseOwner
