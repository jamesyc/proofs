module
public import BHPT.SmallCoreExceptionalLightSingleRun
public import BHPT.SmallCoreSelectedRawSingleton

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster

theorem light_omitted_small {K occ cross loss : Nat}
    (occupied : 10^50*occ≤10300*K+10^33*K)
    (reverse : 10^90*cross≤K)
    (bound : loss≤10009*K*occ+cross*(2000000*K)) :
    1000*loss≤K*K := by
  have a := Nat.mul_le_mul_right K occupied
  have b := Nat.mul_le_mul_right K reverse
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at a
  rw [Nat.mul_assoc] at b
  rw [Nat.mul_comm cross,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm K occ,Nat.mul_comm K cross] at bound
  omega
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


variable (paint : (i : Fin A.U.length)→Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
local notation "JJ" => (jobs Z (V.roster Z A paint) (cells Z A))

theorem cells_iff (x : Ix) (c : Fin 3) :
    (U).get x∈cells Z A c ↔ physicalCell x=c := by
  constructor
  · intro h
    obtain ⟨y,ym,e⟩ := List.mem_map.mp h
    have nd := (List.nodup_append.mp (active_geometry Z A.peel).1).1
    have eq : y=x := Fin.ext (nd.eq_of_getElem_eq y.isLt x.isLt e)
    exact eq ▸ mem_cellRoster.mp ym
  intro e
  exact List.mem_map.mpr ⟨x,mem_cellRoster.mpr e,rfl⟩

theorem stock_address (I : List Ix) (x : Ix) :
    Z.lightStock JJ I ((U).get x)=
      cellCharge (physicalCell x) ((V.roster Z A paint).schedule Z I) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    change HeavyDatedJob.LightChoice.Payment.nameCellMass Z (J:=JJ i) ((U).get x)+
      Z.lightStock JJ I ((U).get x)=_
    rw [ih]
    change _=cellCharge (physicalCell x) (((V.roster Z A paint).rowSchedule Z i)++
      ((V.roster Z A paint).schedule Z I))
    unfold cellCharge
    rw [List.filter_append,mass_append_exact]
    apply congrArg (· + _)
    change mass ((sampled (V.row i).date.todo).filter
      (fun u=>decide ((U).get x∈cells Z A (paint i u)))) (tipCount ((T) i))=_
    unfold rowSchedule mass
    rw [List.filter_map,List.map_map]
    simp only [Function.comp_def,cells_iff,roster]
    simp only [eq_comm]

theorem light_cell_room (i : Ix) (u) :
    (JJ i).cell u⊆U ∧ ((JJ i).cell u).Nodup ∧ ((JJ i).cell u).length≤K/3+1 := by
  obtain ⟨nd,sub,_⟩ := physical_cells Z A
  refine ⟨sub _,nd _,?_⟩
  change ((cells Z A (paint i u)).length≤K/3+1)
  rw [cells,List.length_map]
  exact (cellRoster_verified K _).2.2

theorem stock_range {μ : Nat} (fair : V.Fair Z A (fun i=> !V.heavy i) paint μ 27)
    (x : Fin N) (xm : x∈A.U) :
    3*Z.lightStock JJ (V.lightIds Z A) x≤K*μ+27*K ∧
    K*μ≤3*Z.lightStock JJ (V.lightIds Z A) x+27*K := by
  obtain ⟨z,rfl⟩ := List.get_of_mem xm
  rw [V.stock_address Z A paint _ z]
  exact fair.2 (physicalCell z)

theorem stock_prefix {μ : Nat} (fair : V.Fair Z A (fun i=> !V.heavy i) paint μ 27)
    {I : List Ix} (sub : I.Sublist (V.lightIds Z A))
    (x : Fin N) (xm : x∈A.U) :
    3*Z.lightStock JJ I x≤K*μ+27*K := by
  apply Nat.le_trans _ (V.stock_range Z A paint fair x xm).1
  exact Nat.mul_le_mul_left 3 (mass_sublist sub _)

theorem stopped_scalar {μ : Nat} (fair : V.Fair Z A (fun i=> !V.heavy i) paint μ 27)
    (big : 1000000≤K) (small : μ≤10009*K) {I : List Ix} (sub : I.Sublist (V.lightIds Z A))
    {S E : Z.LightWorld (t:=K)} (run : Z.LightRun JJ U W I S E) (x : Fin N) (xm : x∈U) :
    run.singleMean Z JJ x≤(μ:Rat)+12*(K:Rat) := by
  apply light_raw_upper big small (V.stock_prefix Z A paint fair sub x xm)
  exact (run.single_bounds Z JJ x (333*K/1000) (K/3+1) (Nat.le_refl _) (fun i _=>V.light_cell_room Z A paint i)).1

theorem complete_scalar {μ : Nat} (fair : V.Fair Z A (fun i=> !V.heavy i) paint μ 27)
    (big : 1000000≤K) (small : μ≤10009*K) {I : List Ix} (closed : I=V.lightIds Z A)
    {S E : Z.LightWorld (t:=K)} (run : Z.LightRun JJ U W I S E) (x : Fin N) (xm : x∈U)
    (loss : 1000*run.missingInvoice Z JJ x≤K*K) :
    (μ:Rat)-2*(K:Rat)≤run.singleMean Z JJ x := by
  subst I
  apply light_raw_lower big small (V.stock_range Z A paint fair x xm).2 loss
  exact (run.single_bounds Z JJ x (333*K/1000) (K/3+1) (Nat.le_refl _) (fun i _=>V.light_cell_room Z A paint i)).2

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
