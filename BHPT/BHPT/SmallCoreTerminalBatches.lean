module
public import BHPT.SmallCorePanelTerminalGraft
public import BHPT.SmallCoreTerminalReserveHandoff
public import BHPT.SmallCoreChunkPayment

@[expose] public section

/-! Assemble first and second payments indexed by literal original
copy IDs. A batch may use many destination blocks (the pooled second
payment), but different batches have disjoint destination blocks. -/
namespace BHPT.SmallCore.BipartiteCopies
open Prescribed

variable {b l p : Nat}

def swapSides (G : BipartiteCopies b b p) : BipartiteCopies b b p :=
  ⟨G.right,G.left⟩

structure AddressBatch (G : BipartiteCopies b b p) (l : Nat) where
  ids : List (Fin p)
  addresses : Fin ids.length→Fin l×Fin b
  guestUnique : ∀ a b,G.left (ids.get a)=G.left (ids.get b)→addresses a=addresses b→a=b
  tailUnique : ∀ a b,G.right (ids.get a)=G.right (ids.get b)→addresses a=addresses b→a=b

namespace AddressBatch

variable {G : BipartiteCopies b b p}

def first (j : Fin l) (ids : List (Fin p))
    {L : Fin b→Fin b→Prop} (C : Paint ((G.restrict ids).swapSides) L) : AddressBatch G l :=
  ⟨ids,fun a => (j,C.color a),
    fun a b h eq => C.rightOnce a b h (congrArg Prod.snd eq),
    fun a b h eq => C.leftOnce a b h (congrArg Prod.snd eq)⟩

def second (ids : List (Fin p)) (c : Fin ids.length→Fin l×Fin b)
    (guest : ∀ a b,G.left (ids.get a)=G.left (ids.get b)→c a=c b→a=b)
    (tail : ∀ a b,G.right (ids.get a)=G.right (ids.get b)→c a=c b→a=b) :
    AddressBatch G l := ⟨ids,c,guest,tail⟩

def rows (A : AddressBatch G l) : List (Fin p × (Fin l×Fin b)) :=
  (List.finRange A.ids.length).map (fun e => (A.ids.get e,A.addresses e))

theorem rows_ids (A : AddressBatch G l) : A.rows.map Prod.fst=A.ids := by
  unfold rows
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [Function.comp_def]

theorem mem_rows {A : AddressBatch G l} {r : Fin p×(Fin l×Fin b)} :
    r∈A.rows↔∃ i,A.ids.get i=r.1 ∧ A.addresses i=r.2 := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨i,rfl,rfl⟩
  · rintro ⟨i,a,b⟩
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,Prod.ext a b⟩

theorem within_guest {A : AddressBatch G l} {r s : Fin p×(Fin l×Fin b)}
    (rm : r∈A.rows) (sm : s∈A.rows) (guest : G.left r.1=G.left s.1) (addr : r.2=s.2) :
    r=s := by
  obtain ⟨i,a,b⟩ := mem_rows.mp rm
  obtain ⟨j,c,d⟩ := mem_rows.mp sm
  have ij := A.guestUnique i j (a.symm ▸ c.symm ▸ guest) (b.symm ▸ d.symm ▸ addr)
  subst j
  exact Prod.ext (a.symm.trans c) (b.symm.trans d)

theorem within_tail {A : AddressBatch G l} {r s : Fin p×(Fin l×Fin b)}
    (rm : r∈A.rows) (sm : s∈A.rows) (tail : G.right r.1=G.right s.1) (addr : r.2=s.2) :
    r=s := by
  obtain ⟨i,a,b⟩ := mem_rows.mp rm
  obtain ⟨j,c,d⟩ := mem_rows.mp sm
  have ij := A.tailUnique i j (a.symm ▸ c.symm ▸ tail) (b.symm ▸ d.symm ▸ addr)
  subst j
  exact Prod.ext (a.symm.trans c) (b.symm.trans d)

def addressesOf (banks : List (AddressBatch G l)) : List (Fin p×(Fin l×Fin b)) :=
  banks.flatMap rows

theorem addressesOf_IDs (banks : List (AddressBatch G l)) :
    (addressesOf banks).map Prod.fst=(banks.map AddressBatch.ids).flatten := by
  induction banks with
  | nil => rfl
  | cons bank banks ih =>
    simp only [addressesOf,List.flatMap_cons,List.map_append,List.map_cons,List.flatten_cons,rows_ids]
    unfold addressesOf at ih
    rw [ih]

structure Joined (G : BipartiteCopies b b p) (l : Nat) (banks : List (AddressBatch G l)) where
  head : Fin p→Fin l×Fin b
  exact : ∀ r∈addressesOf banks,head r.1=r.2
  provided : ∀ e,(e,head e)∈addressesOf banks
  sameGuest : ∀ i j,G.left i=G.left j→head i=head j→i=j
  sameTail : ∀ i j,G.right i=G.right j→head i=head j→i=j

/-- Fold exact first and second ledgers into one lookup table. The
destination-block separation is much weaker than assuming physical
edge disjointness; the latter is a theorem below and across blocks. -/
theorem join (banks : List (AddressBatch G l))
    (partition : ((banks.map AddressBatch.ids).flatten).Perm (List.finRange p))
    (separate : ∀ A∈banks,∀ B∈banks,∀ i j,
      (A.addresses i).1=(B.addresses j).1→A=B) : Nonempty (Joined G l banks) := by
  let L := addressesOf banks
  have pp : (L.map Prod.fst).Perm (List.finRange p) := by
    simpa only [L,addressesOf_IDs] using partition
  have uniq : (L.map Prod.fst).Nodup := pp.nodup_iff.mpr (List.nodup_finRange _)
  have pick (e : Fin p) : ∃ r : Fin l×Fin b,(e,r)∈L := by
    obtain ⟨r,m,eq⟩ := List.mem_map.mp (pp.mem_iff.mpr (List.mem_finRange e))
    exact ⟨r.2,by cases r; cases eq; exact m⟩
  let head : Fin p→Fin l×Fin b := fun e => Classical.choose (pick e)
  have provided (e : Fin p) : (e,head e)∈L := Classical.choose_spec (pick e)
  have exactHead (r : Fin p×(Fin l×Fin b)) (rL : r∈L) : head r.1=r.2 :=
    congrArg Prod.snd (Binary.eq_of_nodup_key _ Prod.fst uniq (provided r.1) rL rfl)
  have banksSame (r s : Fin p×(Fin l×Fin b)) (rm : r∈L) (sm : s∈L)
      (same : r.2=s.2) :
      ∃ A∈banks,r∈A.rows ∧ s∈A.rows := by
    obtain ⟨A,am,ra⟩ := List.mem_flatMap.mp rm
    obtain ⟨B,bm,sb⟩ := List.mem_flatMap.mp sm
    obtain ⟨i,ri,ac⟩ := mem_rows.mp ra
    obtain ⟨j,sj,bd⟩ := mem_rows.mp sb
    have eq := separate A am B bm i j (congrArg Prod.fst (ac.trans (same.trans bd.symm)))
    subst B
    exact ⟨A,am,ra,sb⟩
  refine ⟨⟨head,exactHead,provided,?_,?_⟩⟩
  · intro i j g h
    obtain ⟨A,_,f,r⟩ := banksSame (i,head i) (j,head j) (provided i) (provided j) h
    exact congrArg Prod.fst (within_guest f r g h)
  · intro i j g h
    obtain ⟨A,_,f,r⟩ := banksSame (i,head i) (j,head j) (provided i) (provided j) h
    exact congrArg Prod.fst (within_tail f r g h)

end AddressBatch
end BHPT.SmallCore.BipartiteCopies
