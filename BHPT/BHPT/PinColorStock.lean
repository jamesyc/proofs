module
public import BHPT.PinColor
public import BHPT.Degrees

@[expose] public section

namespace BHPT.AtomPrep.PinColor

variable {l r k : Nat}

private theorem weighted_filter_cons {α : Type} (E : List α) (p : α→Bool) (w : α→Nat) (e : α) :
    (((e::E).filter p).map w).sum=(if p e then w e else 0)+((E.filter p).map w).sum := by
  cases hp : p e <;> simp [hp]

private theorem one_color_stock (c : Fin k) (n : Nat) :
    ((List.finRange k).map (fun a => if c=a then n else 0)).sum=n := by
  have p : ((List.finRange k).filter (fun a => decide (c=a))).Perm [c] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun x => by simp [eq_comm])
  have eq (A : List (Fin k)) : (A.map (fun a => if c=a then n else 0)).sum=
      ((A.filter fun a => decide (c=a)).map fun _ => n).sum := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      rw [weighted_filter_cons]
      simp only [List.map_cons,List.sum_cons,ih,decide_eq_true_eq]
  rw [eq]
  have constSum (A : List (Fin k)) : (A.map (fun _ => n)).sum=A.length*n := by
    induction A with
    | nil => simp
    | cons a A ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [constSum,p.length_eq]
  simp

/-- This is a weighted identity for the *original* copies, not just
an edge count. In particular use the indicator of one pin entry as
the weight to recover its exact dyadic stock across color classes. -/
theorem color_partition (E : List (Ink l r k)) (w : Line l r→Nat) :
    ((List.finRange k).map (fun c => ((colorClass E c).map w).sum)).sum=
      ((E.map Prod.fst).map w).sum := by
  induction E with
  | nil =>
    have zero (A : List (Fin k)) : (A.map (fun _ => (0:Nat))).sum=0 := by
      induction A with
      | nil => rfl
      | cons a A h => simp [h]
    exact zero (List.finRange k)
  | cons e E ih =>
    have exp c : ((colorClass (e::E) c).map w).sum=
        (if e.2=c then w e.1 else 0)+((colorClass E c).map w).sum := by
      simp only [colorClass,List.map_map,Function.comp_def]
      rw [weighted_filter_cons]
      simp only [decide_eq_true_eq]
    rw [List.map_congr_left (fun c _ => exp c),Graph.sum_map_add,one_color_stock,ih]
    rfl

theorem dyadic_color_all (E : List (Line l r)) (bound : ∀ v,degree E v≤k) :
    ∃ M : Fin k→List (Line l r),
    (∀ c,(M c).Pairwise (fun e f => ∀ v,touch v e→¬touch v f)) ∧
    (∀ w : Line l r→Nat,
       ((List.finRange k).map (fun c => ((M c).map w).sum)).sum=(E.map w).sum) := by
  obtain ⟨C,e,H⟩ := bipartite_coloring E bound
  exact ⟨colorClass C,fun c => class_matching H c,fun w => e ▸ color_partition C w⟩

end BHPT.AtomPrep.PinColor
