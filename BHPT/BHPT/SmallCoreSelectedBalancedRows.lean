module
public import BHPT.SmallCoreSelectedPrimitiveCaps
public import BHPT.SmallCoreExceptionalHeavyDatedMarch
public import BHPT.SmallCoreExceptionalPhysicalCells

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch
namespace BalancedSchedule
theorem mass_finRange (f : Fin k→Nat) : mass (List.finRange k) f=Series f := by
  simp [mass,List.finRange,Series,Function.comp_def]

theorem indexed_mass (l : List α) (f : α→Nat) :
    Series (fun i=>f (l.get i))=mass l f := by
  have eq : (List.finRange l.length).map l.get=l := by apply List.ext_getElem <;> simp
  rw [←mass_finRange,mass]
  change ((List.finRange l.length).map (f ∘ l.get)).sum=_
  rw [←List.map_map,eq];rfl

open Classical in
theorem cell_extension (l : List α) (nd : l.Nodup) (kind : Fin l.length→Fin 3) :
    ∃ choice : α→Fin 3,∀ i,choice (l.get i)=kind i := by
  let idx (x : α) := ∃i,l.get i=x
  refine ⟨fun x=>if h : idx x then kind (Classical.choose h) else 0,?_⟩
  intro i
  have h : idx (l.get i) := ⟨i,rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact congrArg kind (Fin.ext (nd.eq_of_getElem_eq (Classical.choose h).isLt i.isLt (Classical.choose_spec h)))

theorem cell_eq (l : List α) (f : α→Nat) (kind : α→Fin 3) (alloc : Fin l.length→Fin 3)
    (eq : ∀ i,kind (l.get i)=alloc i) (c : Fin 3) :
    cellCharge c (l.map (fun u=>(kind u,f u)))=binLoad (fun i=>f (l.get i)) alloc c := by
  unfold cellCharge binLoad mass
  rw [DegreeLedger.sum_filter_as_weight,List.map_map]
  have e := indexed_mass l (fun u => if kind u=c then f u else 0)
  simp only [Function.comp_def,decide_eq_true_eq,eq,mass] at *
  exact e.symm

theorem price_bounds {k : Nat} (hk : 0<k) (fee : Fin k→Fin 3→Nat)
    (cap : ∀ i,Series (fee i)≤10009*k)
    (span : ∀ a b,Series (fun i=>fee i a)≤Series (fun i=>fee i b)+9*k) :
    ∃ μ,μ≤10009*k ∧ (k*μ≤Series (fun i => Series (fee i)) ∧ Series (fun i => Series (fee i))<k*μ+k) ∧ ∀ c,3*Series (fun i=>fee i c)≤k*μ+20*k ∧
        k*μ≤3*Series (fun i=>fee i c)+20*k := by
  let B := Series (fun i => Series (fee i))
  have total : B≤k*(10009*k) := by
    have h := DegreeLedger.sum_map_le (List.finRange k) _ (fun _=>10009*k) (fun i _ => cap i)
    change mass (List.finRange k) (fun i=>Series (fee i))≤mass (List.finRange k) (fun _=>10009*k) at h
    rw [mass_finRange,mass_const,List.length_finRange,Nat.mul_comm] at h
    exact h
  let μ := B/k
  have hi : k*μ≤B := Nat.mul_div_le B k
  have lo : B<k*μ+k := by have h := Nat.div_add_mod B k;have q := Nat.mod_lt B hk; unfold μ; omega
  refine ⟨μ,Nat.le_of_mul_le_mul_left (Nat.le_trans hi total) hk,⟨hi,lo⟩,?_⟩
  intro c
  let T (j : Fin 3) := Series (fun i=>fee i j)
  have triple (f : Fin 3→Nat) : Series f=f 0+f 1+f 2 := by
    simp [Series,List.ofFn_succ,Nat.add_assoc]
  have eq : B=T 0+T 1+T 2 := by
    unfold B T
    simp only [triple,series_add]
  have q (a b : Fin 3) : T a≤T b+9*k := span a b
  have r0:=q c 0;have r1:=q c 1;have r2:=q c 2
  have s0:=q 0 c;have s1:=q 1 c;have s2:=q 2 c
  change 3*T c≤_ ∧ _≤3*T c+_
  have t : c=0∨c=1∨c=2 := by omega
  rcases t with rfl|rfl|rfl <;> omega

theorem balanced_rows {k : Nat} (hk : 0<k) {α : Fin k→Type} (L : (i : Fin k)→List (α i))
    (fee : (i : Fin k)→α i→Nat) (nd : ∀ i,(L i).Nodup)
    (small : ∀ i u,u∈L i→fee i u≤9*k) (cap : ∀ i,mass (L i) (fee i)≤10009*k) :
    ∃ (kind : (i : Fin k)→α i→Fin 3) (μ : Nat),μ≤10009*k ∧
      (k*μ≤Series (fun i=>mass (L i) (fee i)) ∧ Series (fun i=>mass (L i) (fee i))<k*μ+k) ∧
      let cost := fun i c => cellCharge c ((L i).map (fun u=>(kind i u,fee i u)))
      (∀ i a b,a≠b→cost i a+cost i b≤6800*k) ∧
      ∀ c,3*Series (fun i=>cost i c)≤k*μ+20*k ∧ k*μ≤3*Series (fun i=>cost i c)+20*k := by
  let w := fun i j => fee i ((L i).get j)
  have bound (i) : Series (w i)≤10009*k := by rw [show Series (w i)=_ from indexed_mass _ _];exact cap i
  obtain ⟨alloc,eq,two,span⟩ := balanced_three_roster w k
    (fun i j=>small i _ (List.get_mem _ j)) bound
  let R := fun i => cell_extension (L i) (nd i) (alloc i)
  let kind := fun i => Classical.choose (R i)
  obtain ⟨μ,lo,quot,rate⟩ := price_bounds hk (fun i=>binLoad (w i) (alloc i))
    (fun i => Nat.le_trans (Nat.le_of_eq (eq i)) (bound i)) span
  have se (i) : Series (binLoad (w i) (alloc i))=mass (L i) (fee i) := (eq i).trans (indexed_mass _ _)
  simp only [se] at quot
  refine ⟨kind,μ,lo,quot,?_⟩
  have e (i c) : cellCharge c ((L i).map (fun u=>(kind i u,fee i u)))=binLoad (w i) (alloc i) c :=
    cell_eq _ _ _ _ (Classical.choose_spec (R i)) c
  simp only [e]
  exact ⟨two,rate⟩

theorem flat_charge (L : List α) (f : α→List ScheduledWeight) (c : Fin 3) :
    cellCharge c (L.flatMap f)= mass L (fun i=>cellCharge c (f i)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,cellCharge,List.filter_append,mass_append_exact]
    exact congrArg (fun t=>cellCharge c (f a)+t) ih

theorem filtered_detailed {k : Nat} (hk : 0<k) {α : Fin k→Type} (L : (i : Fin k)→List (α i))
    (fee : (i : Fin k)→α i→Nat) (nd : ∀ i,(L i).Nodup)
    (small : ∀ i u,u∈L i→fee i u≤9*k) (cap : ∀ i,mass (L i) (fee i)≤10009*k)
    (take : Fin k→Bool) :
    ∃ (kind : (i : Fin k)→α i→Fin 3) (μ : Nat),μ≤10009*k ∧
      (k*μ≤mass ((List.finRange k).filter take) (fun i=>mass (L i) (fee i)) ∧
       mass ((List.finRange k).filter take) (fun i=>mass (L i) (fee i))<k*μ+k) ∧
      let rows := fun i => (L i).map (fun u=>(kind i u,fee i u))
      let total := ((List.finRange k).filter take).flatMap rows
      (∀ i,take i=true→∀ a b,a≠b→cellCharge a (rows i)+cellCharge b (rows i)≤6800*k) ∧
      ∀ c,3*cellCharge c total≤k*μ+20*k ∧ k*μ≤3*cellCharge c total+20*k := by
  let L₀ := fun i=>if take i then L i else []
  obtain ⟨kind,μ,hl,quot,two,funds⟩ := balanced_rows hk L₀ fee
    (fun i=>by unfold L₀; split; exact nd i;exact .nil)
    (fun i u um=>by unfold L₀ at um;split at um;exact small i u um;contradiction)
    (fun i=>by unfold L₀;split;exact cap i;exact Nat.zero_le _)
  have sum : mass ((List.finRange k).filter take) (fun i=>mass (L i) (fee i))=
      Series (fun i=>mass (L₀ i) (fee i)) := by
    rw [←mass_finRange,mass,DegreeLedger.sum_filter_as_weight,mass]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold L₀
    split <;> rfl
  rw [sum]
  refine ⟨kind,μ,hl,quot,?_,?_⟩
  · intro i h
    simpa only [L₀,h,ite_true] using two i
  intro c
  let rows := fun i => (L i).map (fun u=>(kind i u,fee i u))
  have e : cellCharge c (((List.finRange k).filter take).flatMap rows)=
      Series (fun i => cellCharge c ((L₀ i).map (fun u=>(kind i u,fee i u)))) := by
    rw [flat_charge,←mass_finRange,mass,DegreeLedger.sum_filter_as_weight,mass]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold L₀
    split <;> rfl
  rw [show cellCharge c _=_ from e]
  exact funds c
theorem filtered_rows {k : Nat} (hk : 0<k) {α : Fin k→Type} (L : (i : Fin k)→List (α i))
    (fee : (i : Fin k)→α i→Nat) (nd : ∀ i,(L i).Nodup)
    (small : ∀ i u,u∈L i→fee i u≤9*k) (cap : ∀ i,mass (L i) (fee i)≤10009*k)
    (take : Fin k→Bool) :
    ∃ (kind : (i : Fin k)→α i→Fin 3) (μ : Nat),μ≤10009*k ∧
      let rows := fun i => (L i).map (fun u=>(kind i u,fee i u))
      let total := ((List.finRange k).filter take).flatMap rows
      (∀ i,take i=true→∀ a b,a≠b→cellCharge a (rows i)+cellCharge b (rows i)≤6800*k) ∧
      ∀ c,3*cellCharge c total≤k*μ+27*k ∧ k*μ≤3*cellCharge c total+27*k := by
  obtain ⟨kind,μ,sm,_,two,funds⟩ := filtered_detailed hk L fee nd small cap take
  exact ⟨kind,μ,sm,two,fun c=>⟨Nat.le_trans (funds c).1 (Nat.add_le_add_left (by omega) _),
    Nat.le_trans (funds c).2 (Nat.add_le_add_left (by omega) _)⟩⟩
end BalancedSchedule
end BHPT.SmallCore.Regular.Layout
