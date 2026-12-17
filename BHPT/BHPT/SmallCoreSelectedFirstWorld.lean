module
public import BHPT.SmallCoreSelectedActualGeometry

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch BalancedSchedule

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "q₀" => (A.U.length+Z.exceptionPassive.length)

namespace SelectedInputFamily
variable (V : Z.SelectedInputFamily A)
local notation "K" => (A.U.length)
local notation "U" => A.U
local notation "W" => Z.restLabels
local notation "Ix" => (Fin A.U.length)
local notation "T" => (fun i : Fin A.U.length => Z.exceptionalFamily (A.U.get i))
local notation "J" => (10^33:Nat)

theorem heavy_book_nd (i : Ix) : ((V.heavyBook Z A i).map Prod.fst).Nodup := by
  by_cases h : V.heavy i=true
  · have eq := V.heavy_dates Z A i (List.mem_filter.mpr ⟨List.mem_finRange _,h⟩)
    apply eq.nodup_iff.mpr
    apply List.Pairwise.filter
    have nd := (List.nodup_append.mp (V.row i).date.picked).2.1
    have sub : (V.row i).date.aux⊆(V.row i).old :=
      fun _ hu=>(V.row i).date.oldNames.mem_iff.mp (List.mem_append_right _ hu)
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun hu hv ne eq => ne ((V.row i).core.injectiveOn (sub hu) (sub hv) eq))
  simp [heavyBook,h]

theorem heavy_book_large (i : Ix) r (rm : r∈V.heavyBook Z A i) : largeSite K r.2=true := by
  unfold heavyBook at rm
  split at rm
  next h =>
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp (List.mem_filter.mp rm).1
    exact (V.exactClass i u (List.mem_append_right _ um)).trans h
  contradiction

noncomputable def firstWorld {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (M : DonorMeters N) : Z.HeavyWorld K :=
  ⟨E,run,HeavyPairBook.start (fun i=>(V.heavyBook Z A i).map Prod.fst) (V.heavy_book_nd Z A),
    fun _=>0,M⟩

noncomputable def firstState {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (M : DonorMeters N)
    (cap : M.Caps K p) (kind : (i : Ix)→Fin ((T) i).order→Fin 3) :
    (V.roster Z A kind).ActualHeavyDateState Z K (cells Z A)
      ((V.roster Z A kind).schedule Z (V.heavyIds Z A)) (V.heavyBook Z A) (V.heavyIds Z A)
      (V.firstWorld Z A run M) where
  auxBook := WeightedHeavyPrefix.start _ (V.heavy_book_nd Z A) (V.heavy_book_large Z A)
  accounting := ActualHeavyProgress.begin _ _ _
  unplaced := fun _ _=>rfl
  chosenSize := fun _=>Nat.zero_le _
  wholeDonor := cap

theorem prices_of_order {L : List (Fin N×PrimitiveBill N)}
    (order : ((List.finRange K).map (fun i=>((U).get i,(V.row i).primitive))).Perm L)
    (safe : SafeAux Z A L) (price : ∀ x,auxiliaryPrice L x≤J*K) : V.Prices Z A := by
  have mem (i : Ix) : ((U).get i,(V.row i).primitive)∈L :=
    order.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  refine ⟨fun i=>(safe _ (mem i)).1,fun i=>(safe _ (mem i)).2,?_⟩
  intro x
  have perm := order.flatMap_right (fun r=>r.2.auxiliary)
  rw [List.flatMap_map] at perm
  exact Nat.le_trans (Nat.le_of_eq ((perm.map (fun e : Fin N×Nat=>if e.1=x then e.2 else 0)).sum_nat)) (price x)

theorem Prices.aux_size (P : V.Prices Z A) (i : Ix) :
    10^17*(V.row i).date.aux.length≤K := by
  have h := P.row i
  change mass (((V.row i).date.aux).map (fun u=>((V.row i).core.image u,tipCount ((T) i) u))) Prod.snd≤_ at h
  rw [mass,List.map_map] at h
  have lo : mass (V.row i).date.aux (fun _=>10^50)≤J*K := Nat.le_trans
    (DegreeLedger.sum_map_le _ (fun _=>10^50) (tipCount ((T) i)) (fun u um=>
      ((A.M.original _ (List.get_mem _ i)).bounds u
        ((V.row i).source (List.mem_append_right _ um))).1)) h
  rw [mass_const] at lo
  omega

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
