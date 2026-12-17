module
public import BHPT.SmallCoreOrdinaryGeometry
public import BHPT.SmallCoreOrdinaryPayment
public import BHPT.SmallCoreOrdinaryAllSizes

@[expose] public section

/-! One actual ordinary installation, from its source slot roster,
physically seeded positions, safe base stock and actual earlier debits.
The probability risk is closed by the selected-trace theorem. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)
variable {base : Graph w} {zone : List (Fin w)} {cycles : Nat}

/-- Static physical source/machine data for one step; all available
neighbors on the current graph will be derived from the live debit. -/
structure StepSetup (D : OrdinaryDebit base zone K cycles) (row : List (Edge w)) (p : Nat) where
  core : List (Fin w)
  otherBan : List (Fin w)
  safe : Graph w
  parent : Fin w→Prop
  done : List (Fin G.order)
  pending : List (Fin G.order)
  fixed : List (Fin G.order)
  anchor : Fin G.order
  seed : PartialEmbedding G.graph D.live (done++fixed)
  floor : Nat
  floorPos : 0<floor
  lostCap : Nat
  coreND : core.Nodup
  coreOff : ∀ a∈core,a∉zone
  coverRow : vertices row⊆zone
  cross : ∀ y∈zone,∀ a∈core,base.Adj y a
  parentPool : ∀ a∈core,parent a
  preparent : ∀ y∈done,parent (seed.image y)
  layout : ((done++pending)++fixed).Nodup
  cover : ∀ x,x∈S.outside↔x∈((done++pending)++fixed)
  order : (done++pending).Pairwise (fun x y => G.graph.depth anchor x≤G.graph.depth anchor y)
  safeBase : ∀ x,parent x → ∀ a∈core,safe.Adj x a → base.Adj x a
  lost : ∀ x,parent x → D.spent.degree x≤lostCap
  room : (floor+(done++pending).length)+otherBan.length+OrdinaryDebit.banAllowance K p≤core.length
  safeRoom : ∀ x,parent x → (floor+(done++pending).length)+otherBan.length+
    OrdinaryDebit.banAllowance K p+lostCap ≤ (forestNeighbors safe core x).length
  notFixed : ∀ a∈core, ∀ y∈fixed, a≠seed.image y
  seedBase : ∀ x∈pending, ∀ y∈fixed, G.graph.Adj x y → ∀ a∈core, base.Adj a (seed.image y)
  seedRow : ∀ x∈done++fixed,∀ y∈vertices row,base.Adj y (seed.image x)
  seedOff : ∀ x∈done++fixed,seed.image x∉zone
  seedUntouched : ∀ x∈done++fixed,∀ e∈D.spent.edges,¬endpoint e (seed.image x)
  anchorOutside : anchor∈S.outside
  pendingOffAnchor : ∀ x∈pending,x≠anchor
  top : ∀ x∈pending,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length
  density : ((2*K : Nat):Rat) * (((K*p : Nat):Rat)/(floor:Rat)) ≤ 1/1000000000000

/-- The full current original guest, its certified paid row and its
unchanged earlier positions. The hole-free outside map remains
attached so future replay can retain exact physical zone evidence. -/
structure StepResult (D : OrdinaryDebit base zone K cycles) (row : List (Edge w))
    {p : Nat} (A : S.StepSetup D row p) where
  pre : PartialEmbedding G.graph D.live S.outside
  install : S.Installed pre row
  outsideOff : ∀ x∈S.outside,pre.image x∉zone
  seedKeeps : ∀ x∈A.done++A.fixed,pre.image x=A.seed.image x
  pendingPool : ∀ x∈A.pending,pre.image x∈A.core
  pendingUnbanned : ∀ x∈A.pending,pre.image x∉A.otherBan

theorem StepSetup.install (D : OrdinaryDebit base zone K cycles) (row : List (Edge w))
    (p : Nat) (A : S.StepSetup D row p)
    (K0 : 0<K) (past : cycles≤p) (rp : r≤p) (large : 10^16≤p → r=0 ∨ p/3<r)
    (same : row.length=r) (rn : row.Nodup) (matching : physicalMatching row)
    (available : row⊆D.live.edges) :
    Nonempty (S.StepResult D row A) := by
  let j := OrdinaryDebit.contactThreshold K p
  let need := A.floor+(A.done++A.pending).length
  let β := ((K*p : Nat):Rat)/(A.floor:Rat)
  have len : row.length≤p := Nat.le_trans (Nat.le_of_eq same) rp
  obtain ⟨pool,nd,sub,room,neighbor,localRoom,rates,fresh,unbanned⟩ :=
    D.physical_pool A.safe A.core A.otherBan A.coreND row A.coverRow A.cross p need
      A.lostCap A.floor past len K0 A.parent A.safeBase A.lost A.room A.safeRoom
  have liveFromSeed (x : Fin G.order) (hx : x∈A.done++A.fixed) (a : Fin w)
      (edge : base.Adj a (A.seed.image x)) : D.live.Adj a (A.seed.image x) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨e,he,h⟩ := D.spent.edge_hits ((debit_missing_iff base D.spent edge).mp no)
    exact A.seedUntouched x hx e he h.2
  have attached (x : Fin G.order) (hx : x∈A.pending) (y : Fin G.order) (hy : y∈A.fixed)
      (adj : G.graph.Adj x y) (a : Fin w) (ha : a∈pool) : D.live.Adj a (A.seed.image y) :=
    liveFromSeed y (List.mem_append_right _ hy) a (A.seedBase x hx y hy adj a (sub ha))
  have fixedFresh (x : Fin G.order) (hx : x∈A.done++A.fixed) (a : Fin w) (ha : a∈vertices row) :
      D.live.Adj a (A.seed.image x) := liveFromSeed x hx a (A.seedRow x hx a ha)
  obtain ⟨run,enough,each⟩ := S.run_physical_certified D.live row A.anchor pool A.parent
    A.fixed A.done A.pending A.seed A.floor j A.floorPos nd (fun a ha => A.parentPool a (sub ha))
    A.layout A.cover A.order room A.preparent neighbor
    (fun a ha y hy => A.notFixed a (sub ha) y hy) attached fixedFresh
    (fun a ha hz => A.coreOff a (sub ha) (A.coverRow hz)) localRoom
  have β0 : 0≤β := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.floorPos)))
  obtain ⟨tr,legal,all⟩ := S.select_all_rows_from_exposure p rp large row same rn matching
    available A.pending ((List.nodup_append.mp (List.nodup_append.mp A.layout).1).2.1)
    A.anchor (fun x hx => (A.cover x).mpr (List.mem_append_left _ (List.mem_append_right _ hx)))
    A.pendingOffAnchor A.anchorOutside (unavailableIn D.live pool) run A.floor A.floorPos enough
    β β0 j (fun _ => OrdinaryDebit.contactThreshold_cap K p) rates A.top A.density K0 fresh
  obtain ⟨actual,seed,pending⟩ := each tr legal
  obtain ⟨installed⟩ := all actual
  refine ⟨⟨actual.place,installed,?_,seed,fun x hx => sub (pending x hx),fun x hx => unbanned _ (pending x hx)⟩⟩
  intro x hx
  rcases List.mem_append.mp ((A.cover x).mp hx) with earlier | fixed
  · rcases List.mem_append.mp earlier with done | new
    · rw [seed x (List.mem_append_left _ done)]
      exact A.seedOff x (List.mem_append_left _ done)
    · exact A.coreOff (actual.place.image x) (sub (pending x new))
  · rw [seed x (List.mem_append_right _ fixed)]
    exact A.seedOff x (List.mem_append_right _ fixed)

end OrdinarySlots
end BHPT.SmallCore
