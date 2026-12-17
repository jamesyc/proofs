module
public import BHPT.PathCaseActive
public import BHPT.PathCaseMaskTrim

@[expose] public section

/-! Exact D paired-index allocation within each real guest. A chosen
index spends both free coordinates of that index, preserving the
literal complementary mask and distinctness. No independence across
its two coordinate sites is claimed. -/

namespace BHPT.PathCase.SideLayout
open BHPT.SmallCore
variable {n : Nat} (L : SideLayout n)

def eligible (free : Fin (hostOrder n) → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun i => free (L.left.toFun i) && free (L.right.toFun i))

def pairSlots (I : List (Fin n)) : List (Fin (hostOrder n)) :=
  I.flatMap fun i => [L.left.toFun i,L.right.toFun i]

theorem pairSlots_length (I : List (Fin n)) : (L.pairSlots I).length=2*I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [pairSlots,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem pairSlots_nd {I : List (Fin n)} (nd : I.Nodup) : (L.pairSlots I).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp [L.separate i i],?_⟩
  refine nd.imp fun {i k} neq x hx y hy eq => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact neq (L.left.injective eq)
  · exact L.separate i k eq
  · exact L.separate k i eq.symm
  · exact neq (L.right.injective eq)

structure DIndexReceipt (free : Fin (hostOrder n) → Bool) (q : Nat) where
  pick : Fin q → Fin n
  unique : ∀ a b, pick a=pick b → a=b
  leftFree : ∀ a, free (L.left.toFun (pick a))=true
  rightFree : ∀ a, free (L.right.toFun (pick a))=true
  all : List (Fin (hostOrder n))
  names : all = L.pairSlots ((List.finRange q).map pick)
  nd : all.Nodup
  size : all.length=2*q

theorem chooseDIndices (free : Fin (hostOrder n) → Bool) (q : Nat)
    (supply : q≤(L.eligible free).length) : Nonempty (L.DIndexReceipt free q) := by
  let E := L.eligible free
  let I := E.take q
  have ld : I.length=q := by rw [List.length_take,Nat.min_eq_left supply]
  have nd : I.Nodup := (List.take_sublist ..).nodup ((List.nodup_finRange _).filter _)
  let p (a : Fin q) := I.get ⟨a.val,by rw [ld]; exact a.isLt⟩
  have pinj {a b : Fin q} (eq : p a=p b) : a=b :=
    Fin.ext ((List.Nodup.getElem_inj nd).mp eq)
  have elig (a : Fin q) :
      free (L.left.toFun (p a))=true ∧ free (L.right.toFun (p a))=true := by
    have hi : p a∈I := List.get_mem ..
    have he := List.take_subset q E hi
    exact Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2
  have e : (List.finRange q).map p=I := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    apply List.ext_getElem (by simp [ld])
    intro i h1 h2
    simp [p]
  refine ⟨⟨p,fun _ _ => pinj,fun a => (elig a).1,fun a => (elig a).2,L.pairSlots I,?_,?_,?_⟩⟩
  · rw [e]
  · exact L.pairSlots_nd nd
  · rw [L.pairSlots_length,ld]

namespace DIndexReceipt

variable {L} {free : Fin (hostOrder n) → Bool} {q : Nat} (C : L.DIndexReceipt free q)

def remaining (x : Fin (hostOrder n)) : Bool := free x && !(decide (x∈C.all))

theorem after_free (x : Fin (hostOrder n)) : C.remaining x=true ↔ free x=true ∧ x∉C.all := by
  simp [remaining]

theorem original_free (x : Fin (hostOrder n)) (h : x∈C.all) : free x=true := by
  rw [C.names,pairSlots,List.mem_flatMap] at h
  obtain ⟨i,mi,h⟩ := h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact C.leftFree a
  · exact C.rightFree a

theorem after_count : (List.finRange _).countP free =
    (List.finRange _).countP C.remaining + 2*q := by
  let V := (List.finRange (hostOrder n)).filter free
  have sub : C.all⊆V := fun x h =>
    List.mem_filter.mpr ⟨List.mem_finRange _,C.original_free x h⟩
  have e := Hall.length_without ((List.nodup_finRange _).filter free) C.nd sub
  have v : Hall.without V C.all = (List.finRange _).filter C.remaining := by
    unfold V Hall.without remaining
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : x∈C.all <;> simp [h]
  rw [v,C.size] at e
  simpa only [V,←List.countP_eq_length_filter,Nat.add_comm] using e.symm

end DIndexReceipt
end BHPT.PathCase.SideLayout
