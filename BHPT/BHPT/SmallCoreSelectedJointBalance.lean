module
public import BHPT.SmallCoreSelectedMarchScales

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

noncomputable abbrev originals (i : Ix) := sampled (V.row i).date.todo
noncomputable abbrev siteMass (i : Ix) := mass (V.originals Z A i) (tipCount ((T) i))
noncomputable abbrev pickIds (take : Ix→Bool) := (List.finRange K).filter take

variable (shape : p<8*A.U.length)
include shape in
theorem site_mass (i : Ix) : 10000*K≤V.siteMass Z A i ∧ V.siteMass Z A i≤10009*K := by
  rw [siteMass,originals,mass,((V.row i).date.sampled_todo.map _).sum_nat]
  exact (V.row i).chosen_weight_bracket (bounds Z A shape)

def Fair (take : Ix→Bool) (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ slack : Nat) : Prop :=
    let H := V.roster Z A kind
    (∀ i,take i=true→∀ a b,a≠b→cellCharge a (H.rowSchedule Z i)+cellCharge b (H.rowSchedule Z i)≤6800*K) ∧
    ∀ c,3*cellCharge c (H.schedule Z (pickIds Z A take))≤K*μ+slack*K ∧
      K*μ≤3*cellCharge c (H.schedule Z (pickIds Z A take))+slack*K

include shape in
theorem plan_half (take : Ix→Bool) (big : 0<K) :
    ∃ (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ : Nat),μ≤10009*K ∧
      (K*μ≤mass (pickIds Z A take) (V.siteMass Z A) ∧
        mass (pickIds Z A take) (V.siteMass Z A)<K*μ+K) ∧
      V.Fair Z A take kind μ 20 :=
  filtered_detailed big (V.originals Z A) (fun i=>tipCount ((T) i))
    (fun i=>(V.row i).date.sampled_todo.nodup_iff.mpr (List.nodup_append.mp (V.row i).date.picked).1)
    (V.to_move Z A shape) (fun i=>(V.site_mass Z A shape i).2) take

theorem Fair.transport {take : Ix→Bool} {src dst : (i : Ix)→Fin ((T) i).order→Fin 3}
    {μ ν : Nat} (h : V.Fair Z A take src μ 20)
    (same : ∀ i,take i=true→src i=dst i) (step : μ≤ν) (up : ν≤μ+1) :
    V.Fair Z A take dst ν 27 := by
  have row (i : Ix) (hi : take i=true) :
      (V.roster Z A dst).rowSchedule Z i=(V.roster Z A src).rowSchedule Z i := by
    simp only [HeavyDateRoster.rowSchedule,roster,same i hi]
  constructor
  · intro i hi
    rw [row i hi]
    exact h.1 i hi
  intro c
  have eq : (V.roster Z A dst).schedule Z (pickIds Z A take)=
      (V.roster Z A src).schedule Z (pickIds Z A take) := by
    unfold HeavyDateRoster.schedule
    rw [List.flatMap_def,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left (fun i hi=>row i (List.mem_filter.mp hi).2))
  rw [eq]
  have a:=h.2 c
  have b:=Nat.mul_le_mul_left K step
  have d:=Nat.mul_le_mul_left K up
  rw [Nat.mul_add,Nat.mul_one] at d
  omega

theorem split_ids : ((V.heavyIds Z A)++(V.lightIds Z A)).Perm (List.finRange K) :=
  List.filter_append_perm _ _

include shape in
theorem choose_joint (big : 0<K) :
    ∃ (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ ν : Nat),
      μ≤10009*K ∧ (10000*K≤μ+ν ∧ μ+ν≤10009*K) ∧
      V.Fair Z A V.heavy kind μ 27 ∧ V.Fair Z A (fun i=> !V.heavy i) kind ν 27 := by
  obtain ⟨p,μ,hm,⟨ml,mh⟩,hp⟩ := V.plan_half Z A shape V.heavy big
  obtain ⟨q,ν,_,⟨nl,nh⟩,hq⟩ := V.plan_half Z A shape (fun i=> !V.heavy i) big
  let kind := fun i=>if V.heavy i then p i else q i
  have h := hp.transport Z A V (dst:=kind) (ν:=μ) (fun i hi=>by simp [kind,hi]) (by omega) (by omega)
  have j : mass (pickIds Z A V.heavy) (V.siteMass Z A)+mass (pickIds Z A (fun i=> !V.heavy i)) (V.siteMass Z A)=
      mass (List.finRange K) (V.siteMass Z A) := by
    rw [←mass_append_exact]
    exact ((V.split_ids Z A).map _).sum_nat
  have lo : K*(10000*K)≤mass (List.finRange K) (V.siteMass Z A) := by
    apply Nat.le_trans (m:=mass (List.finRange K) (fun _=>10000*K))
    · rw [mass_const,List.length_finRange,Nat.mul_comm];exact Nat.le_refl _
    exact DegreeLedger.sum_map_le _ _ _ (fun i _ => (V.site_mass Z A shape i).1)
  have hi : mass (List.finRange K) (V.siteMass Z A)≤K*(10009*K) := by
    apply Nat.le_trans (m:=mass (List.finRange K) (fun _=>10009*K))
    · exact DegreeLedger.sum_map_le _ _ _ (fun i _ => (V.site_mass Z A shape i).2)
    rw [mass_const,List.length_finRange,Nat.mul_comm];exact Nat.le_refl _
  have tiny : μ+ν≤10009*K := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add];omega) big
  have near : 10000*K≤μ+ν+1 := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=K)
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    omega
  let ν₀ := max ν (10000*K-μ)
  exact ⟨kind,μ,ν₀,hm,by unfold ν₀;omega,h,hq.transport Z A V
    (fun i hi=>by simp [kind,show V.heavy i=false by simpa using hi])
    (by unfold ν₀;omega) (by unfold ν₀;omega)⟩

variable (P : V.Prices Z A)
include shape P in
theorem joint_geometry (deep : (10^55)^100≤K) :
    ∃ (kind : (i : Ix)→Fin ((T) i).order→Fin 3) (μ ν : Nat),
      (V.roster Z A kind).HeavyInitialGeometry Z K U W (cells Z A) J μ (V.heavyBook Z A) (V.heavyIds Z A) ∧
      (10000*K≤μ+ν ∧ μ+ν≤10009*K) ∧
      V.Fair Z A V.heavy kind μ 27 ∧ V.Fair Z A (fun i=> !V.heavy i) kind ν 27 := by
  obtain ⟨kind,μ,ν,sm,limits,h,l⟩ := V.choose_joint Z A shape (Nat.lt_of_lt_of_le (by decide +kernel) deep)
  exact ⟨kind,μ,ν,V.geometry_of_upper Z A P shape deep kind μ sm (fun c=>(h.2 c).1),limits,h,l⟩
include shape P in
theorem light_injection (i : Ix) :
    10000*((V.row i).date.selected.length+(V.row i).date.aux.length)≤K := by
  have lower : mass (V.row i).date.selected (fun _=>10^50)≤10009*K :=
    Nat.le_trans (DegreeLedger.sum_map_le _ (fun _=>10^50) (tipCount ((T) i)) (fun u um=>
      ((A.M.original _ (List.get_mem _ i)).bounds u
        ((V.row i).source (List.mem_append_left _ um))).1))
      (((V.row i).chosen_weight_bracket (bounds Z A shape)).2)
  rw [mass_const] at lower
  have aux := P.aux_size Z A V i
  omega


end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
