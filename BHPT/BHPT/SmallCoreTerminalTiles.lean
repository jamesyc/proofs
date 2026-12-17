module
public import BHPT.SmallCoreTerminalBatches

@[expose] public section

/-! A first tile is a painted list of original tickets. Its second
address stock is computed, not chosen, by taking the literal
unpaid edges of the native pair. -/
namespace BHPT.SmallCore.BipartiteCopies
open Prescribed

variable {b l p : Nat} {G : BipartiteCopies b b p}

structure FirstTile (G : BipartiteCopies b b p) (L : Fin b→Fin b→Prop) (s : Nat) where
  ids : List (Fin p)
  paint : Paint ((G.restrict ids).swapSides) L
  quota : ∀ y,(secondHeads L paint y).length=s

namespace FirstTile
variable {L : Fin b→Fin b→Prop} {s : Nat} (T : FirstTile G L s)

def batch (j : Fin l) : AddressBatch G l := AddressBatch.first j T.ids T.paint

noncomputable def rest (y : Fin b) : List (Fin b) := secondHeads L T.paint y

theorem rest_nd (y : Fin b) : (T.rest y).Nodup :=
  second_heads_nd L T.paint y

theorem rest_ok (y : Fin b) : (T.rest y).length=s := T.quota y

theorem batch_legal (j : Fin l) {r : Fin p×(Fin l×Fin b)} (h : r∈(T.batch j).rows) :
    r.2.1=j ∧ L (G.right r.1) r.2.2 := by
  obtain ⟨e,eq,addr⟩ := AddressBatch.mem_rows.mp h
  change (j,T.paint.color e)=r.2 at addr
  exact ⟨(congrArg Prod.fst addr).symm,eq ▸ (congrArg Prod.snd addr) ▸ T.paint.legal e⟩

theorem rest_exact (j : Fin l) (x y : Fin b) :
    x∈T.rest y ↔ L x y ∧ ¬∃ e,G.right e=x ∧ (e,(j,y))∈(T.batch j).rows := by
  rw [rest,second_heads_mem]
  apply and_congr_right'
  apply not_congr
  constructor
  · rintro ⟨e,tail,color⟩
    exact ⟨T.ids.get e,tail,AddressBatch.mem_rows.mpr ⟨e,rfl,Prod.ext rfl color⟩⟩
  · rintro ⟨e,tail,em⟩
    obtain ⟨i,eq,cl⟩ := AddressBatch.mem_rows.mp em
    change T.ids.get i=e at eq
    exact ⟨i,(congrArg G.right eq).trans tail,congrArg Prod.snd cl⟩
end FirstTile

namespace AddressBatch
variable {banks : List (AddressBatch G l)} (J : Joined G l banks)

theorem mem_joined (e : Fin p) (a : Fin l×Fin b) :
    J.head e=a ↔ ∃ B∈banks,(e,a)∈B.rows := by
  constructor
  · intro h
    exact List.mem_flatMap.mp (h ▸ J.provided e)
  · rintro ⟨B,Bm,eB⟩
    exact J.exact (e,a) (List.mem_flatMap.mpr ⟨B,Bm,eB⟩)
end AddressBatch

end BHPT.SmallCore.BipartiteCopies
