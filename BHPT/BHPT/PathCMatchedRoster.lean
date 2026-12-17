module
public import BHPT.PathCOddFromCrops
public import BHPT.PathCPanelEdits
public import BHPT.PathCChronologicalEdits

@[expose] public section

/-! Stage C.3 reserves only the still-present diagonal edges. The one
sampled pairing supplies both endpoints, and vacancy tests refer to the
same physical graph left by the odd-host payment. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

namespace Sweep
variable (S : Sweep A) (L : SideLayout b)

def diagonals : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (L.arc (i,i)∈S.remainder.edges))

theorem diag_mem (i : Fin b) : i∈S.diagonals L ↔ L.arc (i,i)∈S.remainder.edges := by
  simp [diagonals]

theorem diag_nodup : (S.diagonals L).Nodup := (List.nodup_finRange _).filter _

theorem diag_card : (S.diagonals L).length≤b :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)

def diagPair (i : Fin b) := (L.left.toFun i,L.right.toFun i)

theorem diag_precharge_nd :
    ((S.diagonals L).flatMap (fun i => [(diagPair L i).1,(diagPair L i).2])).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp [diagPair,L.separate i i],?_⟩
  apply (S.diag_nodup L).imp
  intro i j ne x hx y hy eq
  simp only [diagPair,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ne (L.left.injective eq)
  · exact L.separate i j eq
  · exact L.separate j i eq.symm
  · exact ne (L.right.injective eq)

theorem diag_precharge (x : Fin (hostOrder b)) :
    column ((S.diagonals L).flatMap (fun i => [(diagPair L i).1,(diagPair L i).2])) x≤1 :=
  DHall.column_one (S.diag_precharge_nd L) x

/-- A single chronological reserve schedule can be drawn on the
post-odd vacancies before routing, since all prescribed diagonal
edges form one genuine matching. -/
theorem select_matched_guests
    (raw : Fin m→Fin (hostOrder b)→Bool) (J2 : List (Fin m)) (nd : J2.Nodup)
    (r hot : Nat) (budget : (S.diagonals L).length<(hot+1)*r)
    (count : ∀ i∈S.diagonals L,hot+1≤(J2.filter (fun a =>
      S.afterFree L raw a (L.left.toFun i) && S.afterFree L raw a (L.right.toFun i))).length) :
    ∃ f : Fin (S.diagonals L).length→Fin m,
      (∀ i,f i∈J2 ∧ S.afterFree L raw (f i) (L.left.toFun ((S.diagonals L).get i))=true ∧
        S.afterFree L raw (f i) (L.right.toFun ((S.diagonals L).get i))=true) ∧
      ∀ a,column (List.ofFn f) a≤r := by
  let W (i : Fin (S.diagonals L).length) :=
    J2.filter (fun a => S.afterFree L raw a (L.left.toFun ((S.diagonals L).get i)) &&
      S.afterFree L raw a (L.right.toFun ((S.diagonals L).get i)))
  obtain ⟨f,good,cap⟩ := reserve_guests W r hot (fun _ => nd.filter _)
    (fun i => count _ (List.get_mem ..)) budget
  refine ⟨f,?_,cap⟩
  intro i
  have h := List.mem_filter.mp (good i)
  exact ⟨h.1,(Bool.and_eq_true_iff.mp h.2).1,(Bool.and_eq_true_iff.mp h.2).2⟩

theorem matched_room_from_preC
    (raw : Fin m→Fin (hostOrder b)→Bool) (J2 : List (Fin m)) (nd : J2.Nodup)
    (r : Nat) (cap : ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤r)
    (i : Fin b) :
    (J2.filter (fun a => raw a (L.left.toFun i) && raw a (L.right.toFun i))).length ≤
      (J2.filter (fun a => S.afterFree L raw a (L.left.toFun i) &&
        S.afterFree L raw a (L.right.toFun i))).length+r+r := by
  have loss (x : Fin (hostOrder b)) (hx : x≠L.special) :
      edits J2 (fun i => raw i x) (fun i => S.afterFree L raw i x)≤r := by
    unfold edits
    have h := Work.countP_sub J2 (List.finRange m) (fun i => raw i x != S.afterFree L raw i x)
      nd (fun a _ => List.mem_finRange a)
    exact Nat.le_trans h (Nat.le_trans (S.column_edits raw x hx) (cap x hx))
  have h := countP_compare J2 (fun a => raw a (L.left.toFun i) && raw a (L.right.toFun i))
    (fun a => S.afterFree L raw a (L.left.toFun i) && S.afterFree L raw a (L.right.toFun i))
  have e := CPanel.both J2 (fun a => raw a (L.left.toFun i))
    (fun a => S.afterFree L raw a (L.left.toFun i)) (fun a => raw a (L.right.toFun i))
    (fun a => S.afterFree L raw a (L.right.toFun i))
  have w := Nat.add_le_add (loss _ (L.left_active i)) (loss _ (L.right_active i))
  simp only [List.countP_eq_length_filter] at h
  omega

theorem select_matched_from_preC
    (raw : Fin m→Fin (hostOrder b)→Bool) (J2 : List (Fin m)) (nd : J2.Nodup)
    (cap : ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b))
    (stock : ∀ i∈S.diagonals L,5*oddRadius (hostOrder b)+1≤(J2.filter (fun a =>
      raw a (L.left.toFun i) && raw a (L.right.toFun i))).length) :
    ∃ f : Fin (S.diagonals L).length→Fin m,
      (∀ i,f i∈J2 ∧ S.afterFree L raw (f i) (L.left.toFun ((S.diagonals L).get i))=true ∧
        S.afterFree L raw (f i) (L.right.toFun ((S.diagonals L).get i))=true) ∧
      ∀ a,column (List.ofFn f) a≤oddRadius (hostOrder b) := by
  let r := oddRadius (hostOrder b)
  have h : (S.diagonals L).length<(r+1)*r := by
    have p : (S.diagonals L).length≤hostOrder b := Nat.le_trans (S.diag_card L) (by
      unfold hostOrder; omega)
    have k := oddRadius_square (hostOrder b)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt p k) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact S.select_matched_guests L raw J2 nd r r h (fun i hi => by
    have a := S.matched_room_from_preC L raw J2 nd (2*r) cap i
    have b := stock i hi
    omega)

end Sweep
end BHPT.PathCase.StageG
