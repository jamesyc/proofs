module
public import BHPT.SmallCoreSelectedBalancedRows
public import BHPT.SmallCoreSelectedSafeAux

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

noncomputable abbrev heavyIds := (List.finRange K).filter V.heavy
noncomputable abbrev lightIds := (List.finRange K).filter (fun i=> !V.heavy i)
noncomputable def cells (c : Fin 3) := (cellRoster K c).map (A.U.get)
noncomputable def heavyBook (i : Ix) : List (Fin N×Nat) :=
  if V.heavy i then (V.row i).primitive.auxiliary.filter (fun e=>decide (e.1∈U)) else []
noncomputable def roster (kind : (i : Ix)→Fin ((T) i).order→Fin 3) : Z.HeavyDateRoster T :=
  ⟨fun i=>(V.row i).old,fun i=>(V.row i).core,fun i=>(V.row i).date,kind⟩

structure Prices : Prop where
  row : ∀ i,mass (V.row i).primitive.auxiliary Prod.snd≤J*K
  scope : ∀ i e,e∈(V.row i).primitive.auxiliary→e.1∈U++Z.exceptionPassive
  col : ∀ x,forestLoad ((List.finRange K).flatMap (fun i=>(V.row i).primitive.auxiliary)) x≤J*K

theorem physical_cells :
    (∀c,(cells Z A c).Nodup) ∧ (∀c,cells Z A c⊆U) ∧ (∀c,K/3≤(cells Z A c).length) ∧
    ∀ c d,c≠d→∀ x∈cells Z A c,x∉cells Z A d := by
  have nd := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  have inj (i j : Ix) (eq : (U).get i=(U).get j) : i=j :=
    Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt eq)
  refine ⟨fun c=>List.pairwise_map.mpr ((cellRoster_verified K c).1.imp
    (fun h e=>h (inj _ _ e))),?_,?_,?_⟩
  · intro c x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.get_mem _ _
  · intro c
    rw [cells,List.length_map]
    exact (cellRoster_verified K c).2.1
  · intro c d ne x h h'
    obtain ⟨i,ic,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,jd,eq⟩ := List.mem_map.mp h'
    exact cellRoster_apart K c d ne i ic (inj _ _ eq ▸ jd)

theorem mass_sublist {l L : List α} (sub : l.Sublist L) (w : α→Nat) : mass l w≤mass L w := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ (w a))
  | cons_cons a _ ih => exact Nat.add_le_add_left ih (w a)

theorem heavy_sublist (i : Ix) : (V.heavyBook Z A i).Sublist (V.row i).primitive.auxiliary := by
  unfold heavyBook
  split
  · exact List.filter_sublist
  exact List.nil_sublist _

variable (P : V.Prices Z A) (shape : p<8*A.U.length)
include P in
theorem Prices.columns (x : Fin N) : Series (fun i=>forestLoad (V.heavyBook Z A i) x)≤J*K := by
  rw [←mass_finRange]
  have h := P.col x
  rw [forestLoad,mass_flat] at h
  exact Nat.le_trans (DegreeLedger.sum_map_le _ _ _
    (fun i _=>mass_sublist (V.heavy_sublist Z A i) _)) h

include P in
theorem Prices.outer (i : Ix) (u) (um : u∈(V.row i).old) : (V.row i).core.image u∈Z.outerLabels := by
  rcases List.mem_append.mp ((V.row i).date.oldNames.mem_iff.mpr um) with v|v
  · exact List.mem_append_right _ (V.donorAncestors i _ v)
  exact (active_geometry Z A.peel).2.1 (P.scope i ((V.row i).core.image u,tipCount ((T) i) u)
    (List.mem_map.mpr ⟨u,v,rfl⟩))

theorem heavy_dates (i : Ix) (im : i∈V.heavyIds Z A) : ((V.heavyBook Z A i).map Prod.fst).Perm
    (((V.row i).date.aux.map (V.row i).core.image).filter (fun x=>decide (x∈U))) := by
  rw [heavyBook,ite_eq_left (List.mem_filter.mp im).2]
  change ((((V.row i).date.aux.map (fun u=>((V.row i).core.image u,tipCount ((T) i) u))).filter (fun e=>decide (e.1∈U))).map Prod.fst).Perm _
  simp only [List.filter_map,List.map_map,Function.comp_def]
  exact .refl _

include shape in
theorem bounds : q₀≤9*K := by
  rw [show Z.exceptionPassive.length=p by simp [exceptionPassive]]
  omega

include P shape in
theorem Prices.roster_total (i : Ix) :
    mass (sampled (V.row i).date.todo++(V.row i).date.aux) (tipCount ((T) i))≤10^40*K := by
  have s := ((V.row i).chosen_weight_bracket (bounds Z A shape)).2
  have a := P.row i
  change mass ((V.row i).date.aux.map (fun u=>((V.row i).core.image u,tipCount ((T) i) u))) Prod.snd≤_ at a
  rw [mass_append_exact,mass,((V.row i).date.sampled_todo.map _).sum_nat]
  unfold mass at *
  rw [List.map_map] at a
  exact Nat.le_trans (Nat.add_le_add s a) (by omega)

include shape in
theorem to_move (i : Ix) (u) (um : u∈sampled (V.row i).date.todo) :
    tipCount ((T) i) u≤9*K :=
  Nat.le_trans (Nat.le_of_lt (((A.M.original _ (List.get_mem _ i)).bounds u
    ((V.row i).source (List.mem_append_left _ ((V.row i).date.sampled_todo.mem_iff.mp um)))).2.1))
    (bounds Z A shape)

include shape in
theorem align_cells (big : 1000000≤K) :
    ∃ (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ : Nat), μ≤10009*K ∧
    let H := V.roster Z A kind
    (∀ i∈V.heavyIds Z A,∀ a b,a≠b→cellCharge a (H.rowSchedule Z i)+cellCharge b (H.rowSchedule Z i)≤6800*K) ∧
    ∀ c,3*cellCharge c (H.schedule Z (V.heavyIds Z A))≤K*μ+27*K ∧
      K*μ≤3*cellCharge c (H.schedule Z (V.heavyIds Z A))+27*K := by
  have h (i : Ix) : mass (sampled (V.row i).date.todo) (tipCount ((T) i))≤10009*K := by
    rw [mass,((V.row i).date.sampled_todo.map _).sum_nat]
    exact ((V.row i).chosen_weight_bracket (bounds Z A shape)).2
  obtain ⟨kind,μ,sm,b,d⟩ := filtered_rows (k:=K) (by omega)
    (fun i=>sampled (V.row i).date.todo) (fun i=>tipCount ((T) i))
    (fun i=>(V.row i).date.sampled_todo.nodup_iff.mpr (List.nodup_append.mp (V.row i).date.picked).1)
    (V.to_move Z A shape) h V.heavy
  exact ⟨kind,μ,sm,fun i hi=>b i (List.mem_filter.mp hi).2,d⟩

include shape P in
theorem geometry_of_upper (deep : (10^55)^100≤K)
    (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ : Nat) (sm : μ≤10009*K)
    (upper : ∀ c,3*cellCharge c ((V.roster Z A kind).schedule Z (V.heavyIds Z A))≤K*μ+27*K) :
    (V.roster Z A kind).HeavyInitialGeometry Z K U W (cells Z A) J μ (V.heavyBook Z A) (V.heavyIds Z A) := by
  have big : 1000000≤K := Nat.le_trans (by decide +kernel) deep
  obtain ⟨nd,sub,room,apart⟩ := physical_cells Z A
  refine ⟨big,?_,nd,sub,room,apart,?_,fun i _=>P.outer Z A V i,V.heavy_dates Z A,
    fun i _=>V.donorAncestors i,?_,?_,fun i _=>P.roster_total Z A V shape i,
    fun i _=>((V.row i).chosen_weight_bracket (bounds Z A shape)).2,
    fun i=>Nat.le_trans (mass_sublist (V.heavy_sublist Z A i) _) (P.row i),
    P.columns Z A V,sm,?_,upper⟩
  · apply Nat.le_trans _ deep
    unfold heavyPairCutoff
    exact Nat.pow_le_pow_left (by decide +kernel) _
  · intro y hy
    rcases List.mem_append.mp hy with a|b
    · exact (active_geometry Z A.peel).2.1 (List.mem_append_left _ a)
    exact List.mem_append_right _ b
  · intro i hi u hu
    exact (V.exactClass i u (List.mem_append_left _ hu)).trans (List.mem_filter.mp hi).2
  · intro i _ u um
    have here := ((V.row i).date.sampled_todo.append_right (V.row i).date.aux).mem_iff.mp um
    exact ((A.M.original _ (List.get_mem _ i)).bounds u ((V.row i).source here)).1
  intro t ht
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp a
  exact V.to_move Z A shape i u um


include shape P in
theorem initial_geometry (deep : (10^55)^100≤K) :
    ∃ (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ : Nat),
      let H := V.roster Z A kind
      H.HeavyInitialGeometry Z K U W (cells Z A) J μ (V.heavyBook Z A) (V.heavyIds Z A) ∧
      (∀ c,K*μ≤3*cellCharge c (H.schedule Z (V.heavyIds Z A))+27*K) ∧
      (∀ i∈V.heavyIds Z A,∀ a b,a≠b→cellCharge a (H.rowSchedule Z i)+cellCharge b (H.rowSchedule Z i)≤6800*K) := by
  have big : 1000000≤K := Nat.le_trans (by decide +kernel) deep
  obtain ⟨kind,μ,sm,two,d⟩ := V.align_cells Z A shape big
  exact ⟨kind,μ,V.geometry_of_upper Z A P shape deep kind μ sm (fun c=>(d c).1),fun c=>(d c).2,two⟩
end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
