module
public import BHPT.SmallCoreExceptionalDonorInvoice
public import BHPT.SmallCoreExceptionalHeavyMissing
public import BHPT.SmallCoreForestResumeNative

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

local notation "N" => (m+1+p)

/-- All original names, source class reservations, and installed
images are frozen before the row can advance the physical history. -/
structure HeavyDatedJob (T : Tree) where
  old : List (Fin T.order)
  seed : PartialEmbedding T.graph Z.hostGraph old
  originalSelected : List (Fin T.order)
  originalAux : List (Fin T.order)
  root : Fin T.order
  todo : List (CoreMove T.order)
  selectedExact : sampled todo=originalSelected
  marked : (originalSelected++originalAux).Nodup
  fixedAux : originalAux⊆old
  fullCore : (finalLive old todo).Perm T.coreLabels
  cell : Fin T.order→List (Fin N)

namespace HeavyDatedJob
variable {T : Tree} (J : Z.HeavyDatedJob T)

def fullLive := finalLive J.old J.todo

theorem oldInFull : J.old⊆J.fullLive := fun _ h=>List.mem_append_right _ h

structure Choice (E : List (Edge N)) (Q W qBan wBan : List (Fin N)) (floor : Nat)
    (i : Fin k) (B : HeavyPairBook k (Fin N)) (S : Fin N→Nat) where
  walk : CoreRun T (J.seed.ownResidual (Z.internalDebits++E)) J.old
    (J.seed.reopenOwn (Z.internalDebits++E)) J.todo
  ready : HeavyReady i J.cell (tipCount T) floor walk B S
  physical : walk.addresses Q W qBan wBan
  completeMenus : walk.exactCenters Q qBan
  palette : Q++W⊆Z.outerLabels
  oldSafe : ∀ u∈J.old,J.seed.image u∈Z.outerLabels

structure Receipt (E : List (Edge N)) (Q W qBan wBan : List (Fin N)) (i : Fin k) (B : HeavyPairBook k (Fin N))
    (S : Fin N→Nat) (floor : Nat) where
  placement : PartialEmbedding T.graph (J.seed.ownResidual (Z.internalDebits++E)) J.fullLive
  preserved : ∀ u∈J.old,placement.image u=J.seed.image u
  centers : ∀ x∈J.originalSelected,placement.image x∈Q ∧ placement.image x∉qBan
  donors : ∀ x∈donorSites J.todo,placement.image x∈W ∧ placement.image x∉wBan
  bill : List (Move N)
  readback : J.originalSelected.map placement.image=bill.map Move.host
  greedy : Legal S bill
  charged : bill.map Move.weight=J.originalSelected.map (tipCount T)
  framed : HeavyCellMatch J.cell floor bill J.originalSelected
  nextBook : HeavyPairBook k (Fin N)
  atI : nextBook.atGuest i=(J.originalSelected.map placement.image).reverse++B.atGuest i
  selectedI : nextBook.selected i=(J.originalSelected.map placement.image).reverse++B.selected i
  rest : ∀ j,j≠i→nextBook.atGuest j=B.atGuest j ∧ nextBook.selected j=B.selected j
  after : List (Edge N)
  march : Z.EarlyRun Z.hostGraph Z.internalDebits after
  exact : after.Perm (E++placement.payment (PartialEmbedding.resumeOwner J.old))

/-- Each partial frame and the payments refer to the same native
heavy choice, and prior prefix edges are never paid twice. -/
theorem advance (E : List (Edge N)) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (Q W qBan wBan : List (Fin N)) (floor : Nat) (f0 : 0<floor)
    (i : Fin k) (B : HeavyPairBook k (Fin N)) (S : Fin N→Nat)
    (C : Choice Z J E Q W qBan wBan floor i B S) :
    Nonempty (Receipt Z J E Q W qBan wBan i B S floor) := by
  obtain ⟨L,B',reach,law,weight,scope,atI,selected,other⟩ :=
    realize_heavy_run C.walk i J.cell _ floor f0 B S C.ready
  obtain ⟨f,keep,read,centers,donors⟩ :=
    C.walk.place_addresses (L.map Move.host) reach Q W qBan wBan C.physical
  have inside (u : Fin T.order) (um : u∈J.fullLive) : f.image u∈Z.outerLabels := by
    rcases List.mem_append.mp um with hm|hm
    · have appear : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using hm
      exact ((roster_split J.todo u).mp appear).elim
        (fun h=>C.palette (List.mem_append_left _ (centers u h).1))
        (fun h=>C.palette (List.mem_append_right _ (donors u h).1))
    · exact (keep u hm).symm ▸ C.oldSafe u hm
  obtain ⟨after,⟨march⟩,exactBill⟩ :=
    EarlyRun.append_native_resume Z run J.seed f keep J.oldInFull inside
  rw [J.selectedExact] at read scope weight centers
  exact ⟨⟨f,keep,centers,donors,L,read,law,weight,scope,B',read.symm ▸ atI,read.symm ▸ selected,other,after,march,exactBill⟩⟩

end HeavyDatedJob
end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {families : Family k} (jobs : ∀ i,Z.HeavyDatedJob (families i)) (floor : Nat)

structure HeavyWorld (k : Nat) where
  paid : List (Edge N)
  timeline : Z.EarlyRun Z.hostGraph Z.internalDebits paid
  pairs : HeavyPairBook k (Fin N)
  loads : Fin N→Nat
  meter : DonorMeters N

namespace HeavyDatedJob.Receipt
variable {T : Tree} {J : Z.HeavyDatedJob T}
  {E : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))}
  {i : Fin k} {B : HeavyPairBook k (Fin (m+1+p))} {S : Fin (m+1+p)→Nat} {floor : Nat}
  (Rct : HeavyDatedJob.Receipt Z J E Q W qBan wBan i B S floor)

/-- Only original vertices entered in this suffix are newly billed.
Donor ancestors in the preinstalled prefix were charged by their
own dated frame, with the same frozen selected roster. -/
theorem todo_to_live (u : Fin T.order) (um : u∈J.todo.map Prod.fst) : u∈J.fullLive := by
  apply List.mem_append_left
  simpa only [List.map_reverse,List.mem_reverse] using um

noncomputable def newOriginal :
    PartialEmbedding T.graph (J.seed.ownResidual (Z.internalDebits++E)) (J.todo.map Prod.fst) where
  image := Rct.placement.image
  injectiveOn := fun a b e => Rct.placement.injectiveOn (todo_to_live Z _ a) (todo_to_live Z _ b) e
  adjacent := fun a b e => Rct.placement.adjacent (todo_to_live Z _ a) (todo_to_live Z _ b) e

noncomputable def nextMeter (D : DonorMeters N) :=
  (DonorMeters.originalDonors (newOriginal Z Rct) W J.root J.originalSelected J.originalAux []).append D

theorem next_meter_caps (S0 : DonorMeters N) {m₀ p₀ K C : Nat}
    (before : S0.Caps m₀ p₀) (scheduled : S0.ban m₀ p₀⊆wBan)
    (disjoint : ∀ y∈W,y∉Q)
    (large : ∀ u∈J.originalSelected++J.originalAux,K≤tipCount T u)
    (total : mass (J.originalSelected++J.originalAux) (tipCount T)≤C*m₀)
    (tiny : 10000000000*C≤K) (k0 : 0<K)
    (stock : mass J.originalSelected (tipCount T)≤10009*m₀) :
    (nextMeter Z Rct S0).Caps m₀ p₀ := by
  have names : (J.todo.map Prod.fst).Nodup := by
    have all := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
    change (J.todo.reverse.map Prod.fst++J.old).Nodup at all
    have h := (List.nodup_append.mp all).1
    rw [List.map_reverse] at h
    exact (List.reverse_perm _).nodup_iff.mp h
  apply DonorMeters.record_original_with_roster S0 (newOriginal Z Rct) W _ _ _
    (spread:=[]) names before (List.nodup_append.mp J.marked).1 List.nodup_nil
    large total tiny k0 stock (by simp [mass])
  intro u um uw hb
  change Rct.placement.image u∈W at uw
  change Rct.placement.image u∈S0.ban m₀ p₀ at hb
  rcases (roster_split J.todo u).mp um with sm|dm
  · exact disjoint _ uw (Rct.centers u (J.selectedExact ▸ sm)).1
  · exact (Rct.donors u dm).2 (scheduled hb)

end HeavyDatedJob.Receipt

set_option genSizeOf false in
/-- A family trace advances the same physical world after every
original guest. Later witnesses depend on the really chosen receipt. -/
inductive HeavyFamilyRun (jobs : ∀ i,Z.HeavyDatedJob (families i)) (Q W qBan : List (Fin N)) (floor : Nat) :
    List (Fin k) → Z.HeavyWorld k → Z.HeavyWorld k → Type where
  | done (world) : HeavyFamilyRun jobs Q W qBan floor [] world world
  | add {i I start stop} (wBan : List (Fin N))
      (R : HeavyDatedJob.Receipt Z (jobs i) start.paid Q W qBan wBan i start.pairs start.loads floor)
      (rest : HeavyFamilyRun jobs Q W qBan floor I ⟨R.after,R.march,R.nextBook,final start.loads R.bill,R.nextMeter Z start.meter⟩ stop) :
      HeavyFamilyRun jobs Q W qBan floor (i::I) start stop

theorem heavy_family_run (Q W qBan : List (Fin N)) (f0 : 0<floor)
    (live : List (Fin k)→Z.HeavyWorld k→Prop)
    (offer : ∀ i I S,live (i::I) S →
      ∃ wBan,∃ _J : HeavyDatedJob.Choice Z (jobs i) S.paid Q W qBan wBan floor i S.pairs S.loads,
        ∀ R : HeavyDatedJob.Receipt Z (jobs i) S.paid Q W qBan wBan i S.pairs S.loads floor,
          live I ⟨R.after,R.march,R.nextBook,final S.loads R.bill,R.nextMeter Z S.meter⟩)
    (I : List (Fin k)) (S : Z.HeavyWorld k) (valid : live I S) :
    ∃ out : Z.HeavyWorld k,Nonempty (Z.HeavyFamilyRun jobs Q W qBan floor I S out) := by
  induction I generalizing S with
  | nil => exact ⟨S,⟨.done S⟩⟩
  | cons i I ih =>
    obtain ⟨ban,M,retain⟩ := offer i I S valid
    obtain ⟨R⟩ := HeavyDatedJob.advance Z (jobs i) S.paid S.timeline _ _ _ ban floor f0 i
      S.pairs S.loads M
    obtain ⟨T,⟨rest⟩⟩ := ih _ (retain R)
    exact ⟨T,⟨.add ban R rest⟩⟩

end BHPT.SmallCore.Regular.Layout
