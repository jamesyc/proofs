module
public import BHPT.AtomDecompMorder
public import BHPT.AtomDecompKtotal

@[expose] public section

/-! Integer billing with actual multiplicity. A bill may ask for
several ports or none, and the original site list indexes all
redistribution targets, even if two targets share the same host. -/
namespace BHPT.AtomPrep.Tariff
open Decomp
variable {α β : Type}

theorem inject {L : List α} (d : L.Nodup) (J : List β) (f : α→β)
    (u : α→Nat) (v : β→Nat) (inside : ∀ x∈L,f x∈J)
    (one : ∀ x∈L,∀ y∈L,f x=f y→x=y) (le : ∀ x∈L,u x≤v (f x)) :
    (L.map u).sum≤(J.map v).sum := by
  induction L generalizing J with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    have h := List.nodup_cons.mp d
    have xm : x∈x::L := List.mem_cons_self
    obtain ⟨A,B,e⟩ := List.append_of_mem (inside _ xm)
    have sub (y) (m : y∈L) : f y∈A++B := by
      have my := List.mem_cons_of_mem x m
      have b := inside _ my
      rw [e,List.mem_append,List.mem_cons] at b
      exact List.mem_append.mpr (b.imp_right fun b =>
        b.resolve_left (fun eq => h.1 ((one _ my _ xm eq) ▸ m)))
    have p := ih h.2 (A++B) sub
      (fun _ a _ b => one _ (List.mem_cons_of_mem _ a) _ (List.mem_cons_of_mem _ b))
      (fun _ a => le _ (List.mem_cons_of_mem _ a))
    have r := le _ xm
    rw [List.map_append,List.sum_append] at p
    rw [e,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

theorem filter (L : List α) (p : α→Bool) (f : α→Nat) :
    ((L.filter p).map f).sum = (L.map fun a => if p a then f a else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h,ih]

theorem scalar (L : List α) (f : α→Nat) (k : Nat) :
    (L.map (fun a => k*f a)).sum=k*(L.map f).sum :=
  SmallCore.mass_scale _ _ _

theorem swap (L : List α) (J : List β) (f : α→β→Nat) :
    (L.map fun a => (J.map (f a)).sum).sum =
      (J.map fun b => (L.map fun a => f a b).sum).sum := by
  induction L with
  | nil => simp [DegreeLedger.sum_map_const]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (Graph.sum_map_add J (f a) _).symm

theorem point {L : List α} {a : α} (h : a∈L) (f : α→Nat) : f a≤(L.map f).sum := by
  obtain ⟨A,B,e⟩ := List.append_of_mem h
  rw [e,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

theorem scaled_filter (L : List α) (p : α→Bool) (k : Nat) :
    (L.map (fun a => if p a then k else 0)).sum=k*(L.filter p).length :=
  (filter L p (fun _ => k)).symm.trans (DegreeLedger.sum_map_const _ k)

theorem nested (L : List α) (f : α→List β) (u : β→Nat) :
    ((L.flatMap f).map u).sum=(L.map fun a => ((f a).map u).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem vertices_eq {n} (p : Fin n→Prop) [DecidablePred p] :
    (List.finRange n).filter (fun a => decide (p a)) = vertices p := by
  unfold vertices
  apply congrArg (fun q => (List.finRange n).filter q)
  funext a
  exact congrArg (fun d : Decidable (p a) => @decide _ d) (Subsingleton.elim _ _)

theorem masked (L : List α) (p : α→Prop) [DecidablePred p] (f : α→Nat) :
    (L.map (fun a => if p a then f a else 0)).sum =
      ((L.filter fun a => decide (p a)).map f).sum := by
  rw [filter]
  simp only [decide_eq_true_eq]

theorem masked_bound (L : List α) (p : α→Prop) [DecidablePred p] (f : α→Nat)
    (k : Nat) (bound : ∀ a, p a → f a≤k) :
    (L.map (fun a => if p a then f a else 0)).sum ≤ k*(L.filter fun a => decide (p a)).length := by
  rw [masked]
  exact sum_bounded _ _ _ (fun a m => bound a (of_decide_eq_true (List.mem_filter.mp m).2))

theorem charge_union (L : List α) (p : α→Prop) [DecidablePred p] (f : α→Nat)
    (J : List β) (q : α→β→Prop) [∀ a,DecidablePred (q a)]
    (hit : ∀ a∈L,p a→∃ b∈J,q a b) :
    (L.map (fun a => if p a then f a else 0)).sum ≤
      (J.map fun b => (L.map fun a => if q a b then f a else 0).sum).sum := by
  rw [←swap L J (fun a b => if q a b then f a else 0)]
  apply DegreeLedger.sum_map_le
  intro a ma
  by_cases h : p a
  · obtain ⟨b,m,t⟩ := hit a ma h
    rw [ite_eq_left h]
    exact Nat.le_trans (Nat.le_of_eq (ite_eq_left t).symm) (point m (fun b =>
      if q a b then f a else 0))
  · rw [ite_eq_right h]
    exact Nat.zero_le _

theorem image_le {L : List α} (d : L.Nodup) (J : List β)
    (f : α→List β) (w : β→Nat) (u : α→Nat)
    (mem : ∀ x∈L,f x⊆J) (nd : ∀ x∈L,(f x).Nodup)
    (inj : ∀ x∈L,∀ y∈L,∀ z∈f x,z∈f y→x=y)
    (le : ∀ x∈L,u x≤((f x).map w).sum) :
    (L.map u).sum≤(J.map w).sum := by
  have h := DegreeLedger.sum_map_le L u (fun a => ((f a).map w).sum) le
  rw [←nested] at h
  apply Nat.le_trans h
  apply inject (charge d f nd inj) J id w w
  · intro z m
    obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp m
    exact mem _ ha m
  · exact fun _ _ _ _ e => e
  · exact fun _ _ => Nat.le_refl _

end BHPT.AtomPrep.Tariff
