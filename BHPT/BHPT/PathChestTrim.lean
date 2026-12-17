module
public import BHPT.PathChestSequential

@[expose] public section

/-! Robustness of a bipartite demand graph under an adversarial
deletion at each endpoint. The reserve is paid only on the smaller
bank of any cut, rather than on both full vertex classes. -/

namespace BHPT.PathCase
open SmallCore

variable {b j n p : Nat}

def CutRoom (G : BipartiteCopies n n p) (d loss : Nat) : Prop :=
  ∀ X Y, X.Nodup → Y.Nodup → Y.length < X.length →
    d * (X.length - Y.length) + loss * min X.length (n - Y.length) ≤
    (G.crossing X Y).length

theorem sum_bucket_bound {α : Type} (E : List α) (key : α → Fin n)
    (X : List (Fin n)) (nd : X.Nodup) (a : Nat)
    (bound : ∀ i, (bucket E key i).length ≤ a) :
    (E.filter fun e => decide (key e ∈ X)).length ≤ a * X.length := by
  rw [←mass_bucket X nd,←mass_const]
  exact DegreeLedger.sum_map_le _ _ _ (fun i _ => bound i)

theorem complement_length (Y : List (Fin n)) (nd : Y.Nodup) :
    ((List.finRange n).filter fun i => decide (i ∉ Y)).length = n - Y.length := by
  have full : ((List.finRange n).filter fun i => decide (i ∈ Y)).length = Y.length := by
    have h : ((List.finRange n).filter fun i => decide (i ∈ Y)).Nodup :=
      (List.nodup_finRange n).filter _
    apply Nat.le_antisymm
    · exact h.length_le_of_subset fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
    · exact nd.length_le_of_subset fun i hi =>
        List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hi⟩
  have eq := Graph.length_filter_split (List.finRange n) (fun i => decide (i ∈ Y))
  rw [full,List.length_finRange] at eq
  simp only [decide_not] at *
  omega

theorem restricted_cut (G : BipartiteCopies n n p)
    (E : List (Fin p)) (X Y : List (Fin n)) :
    ((G.restrict E).crossing X Y).length =
    (E.filter fun e => decide (G.left e ∈ X ∧ G.right e ∉ Y)).length := by
  let P := fun e => decide (G.left e ∈ X ∧ G.right e ∉ Y)
  change _ = (List.filter P E).length
  conv => rhs; arg 1; arg 2; rw [← complete_index E]
  rw [List.filter_map,List.length_map]
  rfl

theorem cut_kept (G : BipartiteCopies n n p) (d loss : Nat)
    (keep : Fin p → Bool) (room : CutRoom G d loss)
    (left : ∀ i, (bucket ((List.finRange p).filter fun e => !keep e) G.left i).length ≤ loss)
    (right : ∀ i, (bucket ((List.finRange p).filter fun e => !keep e) G.right i).length ≤ loss)
    (X Y : List (Fin n)) (xn : X.Nodup) (yn : Y.Nodup) :
    d * (X.length - Y.length) ≤
      ((G.restrict ((List.finRange p).filter keep)).crossing X Y).length := by
  by_cases h : Y.length < X.length
  · let bad := (List.finRange p).filter fun e => !keep e
    let miss := (G.crossing X Y).filter fun e => !keep e
    let Z := (List.finRange n).filter fun i => decide (i ∉ Y)
    have zn : Z.Nodup := (List.nodup_finRange n).filter _
    have mn : miss.Nodup := ((List.nodup_finRange p).filter _).filter _
    have subl : miss ⊆ (bad.filter fun e => decide (G.left e ∈ X)) := by
      intro e he
      simp [miss,BipartiteCopies.crossing] at he
      simp [bad,he]
    have subr : miss ⊆ (bad.filter fun e => decide (G.right e ∈ Z)) := by
      intro e he
      simp [miss,BipartiteCopies.crossing] at he
      simp [bad,Z,he]
    have hl := Nat.le_trans (mn.length_le_of_subset subl)
      (sum_bucket_bound bad G.left X xn loss left)
    have hr := Nat.le_trans (mn.length_le_of_subset subr)
      (sum_bucket_bound bad G.right Z zn loss right)
    rw [show Z.length = n - Y.length from complement_length _ yn] at hr
    have m : miss.length ≤ loss * min X.length (n - Y.length) := by
      by_cases ord : X.length ≤ n - Y.length
      · rwa [Nat.min_eq_left ord]
      · rwa [Nat.min_eq_right (by omega)]
    have part := Graph.length_filter_split (G.crossing X Y) keep
    have ps : ((G.restrict ((List.finRange p).filter keep)).crossing X Y).length =
        ((G.crossing X Y).filter keep).length := by
      rw [restricted_cut]
      simp [BipartiteCopies.crossing,List.filter_filter,Bool.and_comm]
    change ((G.crossing X Y).filter keep).length + miss.length = _ at part
    have r := room X Y xn yn h
    omega
  · simp [Nat.sub_eq_zero_of_le (by omega : X.length ≤ Y.length)]

namespace Chest.Net

variable {C : Chest b j} {L : List (Triangle b)} {z : Fin b}
    (A : C.Net L z [] n p) (D : List (Diamond b j))

def live (e : Fin p) : Bool :=
  decide (C.openSlot D (A.link e).physical (A.link e).req)

def banned : List (Fin p) := (List.finRange p).filter fun e => !A.live D e
def kept : List (Fin p) := (List.finRange p).filter (A.live D)

def trim : C.Net L z D n (A.kept D).length where
  graph := A.graph.restrict (A.kept D)
  row := A.row
  col := A.col
  rows := A.rows
  cols := A.cols
  link i := A.link ((A.kept D).get i)
  left _ := A.left _
  right _ := A.right _
  openLink i := of_decide_eq_true (List.mem_filter.mp (List.get_mem (A.kept D) i)).2
  unique i k h := by
    have hn : (A.kept D).Nodup := (List.nodup_finRange p).filter _
    exact Fin.ext (hn.getElem_inj.mp (A.unique _ _ h))

theorem surviving {d loss : Nat} (room : CutRoom A.graph d loss)
    (left : ∀ i, (bucket (A.banned D) A.graph.left i).length ≤ loss)
    (right : ∀ i, (bucket (A.banned D) A.graph.right i).length ≤ loss) :
    (A.trim D).Cuts d :=
  cut_kept A.graph d loss (A.live D) room left right

end Chest.Net
end BHPT.PathCase
