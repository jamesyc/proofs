module
public import BHPT.PathCaseDIndices
public import BHPT.PathCaseTestTransfer
public import BHPT.DegreeLedger

@[expose] public section

/-! An independent supersample is converted to exactly the genuine
number of J0 pairs in each guest, without conditioning the experiment on
row totals. The repair is simultaneous in rows and columns. -/

namespace BHPT.PathCase
open BHPT.SmallCore

variable {g n : Nat}

namespace SideLayout
variable (L : SideLayout n)

theorem selected_pairSlots_nodup {I : List (Fin n)} (nd : I.Nodup) :
    (L.pairSlots I).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp [L.separate i i],?_⟩
  refine nd.imp fun {i k} neq x hx y hy eq => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact neq (L.left.injective eq)
  · exact L.separate i k eq
  · exact L.separate k i eq.symm
  · exact neq (L.right.injective eq)

def DIndexReceipt.ofSelected
    (free : Fin (hostOrder n) → Bool) (q : Nat) (I : List (Fin n))
    (size : I.length=q) (nd : I.Nodup) (sub : I⊆L.eligible free) :
    L.DIndexReceipt free q := by
  let p (a : Fin q) := I.get ⟨a.val,by rw [size]; exact a.isLt⟩
  have pinj {a b : Fin q} (eq : p a=p b) : a=b :=
    Fin.ext ((List.Nodup.getElem_inj nd).mp eq)
  have elig (a : Fin q) :
      free (L.left.toFun (p a))=true ∧ free (L.right.toFun (p a))=true :=
    Bool.and_eq_true_iff.mp (List.mem_filter.mp (sub (List.get_mem ..))).2
  have e : (List.finRange q).map p=I := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    apply List.ext_getElem (by simp [size])
    intro i h1 h2
    simp [p]
  refine ⟨p,fun _ _ => pinj,fun a => (elig a).1,fun a => (elig a).2,L.pairSlots I,?_,?_,?_⟩
  · rw [e]
  · exact L.selected_pairSlots_nodup nd
  · rw [L.pairSlots_length,size]

end SideLayout

namespace DPair
abbrev Address (g n : Nat) := Fin g × Fin n

def addresses (g n : Nat) : List (Address g n) :=
  (List.finRange g).flatMap fun i => (List.finRange n).map (Prod.mk i)

theorem addresses_nodup : (addresses g n).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => ?_,?_⟩
  · exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne h =>
      ne (congrArg Prod.snd h))
  · refine (List.nodup_finRange _).imp fun {i k} neq a ha b hb e => ?_
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact neq (congrArg Prod.fst e)

@[simp] theorem mem_addresses (a : Address g n) : a∈addresses g n :=
  List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩⟩

def sample (eligible : Fin g → List (Fin n)) (ω : Address g n → Bool) (i : Fin g) :
    List (Fin n) := (eligible i).filter fun k => ω (i,k)

structure Trim (S : Fin g → List (Fin n)) (q rowCap colCap : Nat) where
  kept : Fin g → List (Fin n)
  removed : Fin g → List (Fin n)
  keptDistinct : ∀ i, (kept i).Nodup
  removedDistinct : ∀ i, (removed i).Nodup
  sameStock : ∀ i,(removed i++kept i).Perm (S i)
  keptSize : ∀ i,(kept i).length=q
  removedSize : ∀ i,(removed i).length≤rowCap
  columns : ∀ x,column (List.ofFn removed).flatten x≤colCap

theorem trim (S : Fin g → List (Fin n)) (q rowCap colCap : Nat)
    (nd : ∀ i, (S i).Nodup) (lo : ∀ i,q≤(S i).length)
    (hi : ∀ i,(S i).length≤q+rowCap) (money : g*rowCap<(q+1)*colCap) :
    Nonempty (Trim S q rowCap colCap) := by
  let mk (i : Fin g) : TrimJob n := ⟨S i,nd i,q,lo i⟩
  let W := List.ofFn mk
  have budget : (W.map TrimJob.spend).sum≤g*rowCap := by
    have h := DegreeLedger.sum_map_le W TrimJob.spend (fun _ => rowCap) (fun a ha => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      have b := hi i
      change (S i).length-q≤rowCap
      omega)
    rw [DegreeLedger.sum_map_const,List.length_ofFn,Nat.mul_comm] at h
    exact h
  have slack : ∀ J∈W,J.spend+q≤J.stock.length := by
    intro J hj
    unfold TrimJob.spend
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    change (S i).length-q+q≤(S i).length
    exact Nat.le_of_eq (Nat.sub_add_cancel (lo i))
  obtain ⟨D,⟨batch⟩,cap⟩ := TrimBatch.choose W [] colCap q
    (by rw [List.length_nil,Nat.zero_add]; exact Nat.lt_of_le_of_lt budget money)
    (by intro; simp [column]) slack
  have len : W.length=g := List.length_ofFn
  let R (i : Fin g) : (mk i).Cut := by
    let k : Fin W.length := Fin.cast len.symm i
    have ev : W.get k = mk i := by
      simp [W,k]
    exact ev ▸ batch.row k
  have rows : ((List.ofFn fun i => (R i).deleted).flatten).Perm D := by
    have e : (List.ofFn fun i => (R i).deleted) =
        (List.ofFn fun j => (batch.row j).deleted) := by
      apply List.ext_getElem
      · simp [len]
      · intro i a b
        simp only [List.getElem_ofFn]
        have e : Fin.cast len.symm (⟨i,by simpa using a⟩ : Fin g) =
            (⟨i,by simpa using b⟩ : Fin W.length) := Fin.ext rfl
        unfold R
        dsimp only
        have drop {K K' : TrimJob n} (h : K=K') (C : K.Cut) :
            (h ▸ C : K'.Cut).deleted=C.deleted := by cases h; rfl
        rw [drop]
        congr
    rw [e]
    exact batch.exact_column_ledger
  refine ⟨⟨fun i => (R i).remaining,fun i => (R i).deleted,
    fun i => Hall.without_nodup (nd i),fun i => (R i).nd,fun i => (R i).exact_edges,
    fun i => (R i).remaining_length,?_,?_⟩⟩
  · intro i
    rw [(R i).exact]
    change (S i).length-q≤rowCap
    have h := hi i
    omega
  · intro x
    unfold column at *
    rw [rows.countP_eq]
    simpa using cap x

namespace Trim
variable {S : Fin g → List (Fin n)} {q r c : Nat} (T : Trim S q r c)

theorem kept_mem (i : Fin g) (x : Fin n) (h : x∈T.kept i) : x∈S i :=
  (T.sameStock i).mem_iff.mp (List.mem_append_right _ h)

theorem removed_mem (i : Fin g) (x : Fin n) (h : x∈T.removed i) : x∈S i :=
  (T.sameStock i).mem_iff.mp (List.mem_append_left _ h)

theorem in_kept (nd : ∀ i,(S i).Nodup) (i : Fin g) (x : Fin n) :
    x∈T.kept i ↔ x∈S i ∧ x∉T.removed i := by
  have p := (T.sameStock i).nodup_iff.mpr (nd i)
  have no := (List.nodup_append.mp p).2.2
  constructor
  · intro h
    exact ⟨T.kept_mem i x h,fun a => no x a x h rfl⟩
  · intro h
    exact (List.mem_append.mp ((T.sameStock i).mem_iff.mpr h.1)).resolve_left h.2

def pickBit (a : Address g n) : Bool := decide (a.2∈T.kept a.1)

theorem trim_only (nd : ∀ i,(S i).Nodup) (a : Address g n) :
    T.pickBit a = (decide (a.2∈S a.1) && !(decide (a.2∈T.removed a.1))) := by
  apply Bool.eq_iff_iff.mpr
  simp [pickBit,T.in_kept nd]

def receipt (L : SideLayout n) (free : Fin g → Fin (hostOrder n) → Bool)
    (sub : ∀ i, S i⊆L.eligible (free i)) (i : Fin g) : L.DIndexReceipt (free i) q :=
  SideLayout.DIndexReceipt.ofSelected L (free i) q (T.kept i) (T.keptSize i)
    (T.keptDistinct i) (fun x h => sub i (T.kept_mem i x h))

end Trim
end DPair
end BHPT.PathCase
