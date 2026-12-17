module
public import BHPT.PathChestIncidence

@[expose] public section

/-! Only positive bids are offered: an extra zero-bid match is
not ruled out by the matching theorem. -/
namespace BHPT.PathCase.Engine.Round
open Linear
variable {b : Nat}

structure Book (b : Nat) where
  M : List (Fin b)
  simple : M.Nodup
  pay : Trio b → Rat
  positive : ∀ d ∈ cells M, 0 ≤ pay d

namespace Book
variable (B : Book b)

def offered := (cells B.M).filter (fun d => decide (0 < B.pay d))

theorem offer_iff (d : Trio b) :
    d ∈ B.offered ↔ d ∈ cells B.M ∧ 0 < B.pay d := by
  simp [offered]

theorem distinct : B.offered.Nodup :=
  (grid_simple B.simple (grid_simple B.simple B.simple)).filter _

abbrev resources := (board B.M).length + 1
abbrev bids := B.offered.length

def proposal (i : Fin B.bids) := B.offered.get i

theorem live (i : Fin B.bids) : B.proposal i ∈ B.offered := List.get_mem _ _

theorem proposal_inj {i j : Fin B.bids} (e : B.proposal i = B.proposal j) : i = j :=
  Fin.ext (B.distinct.getElem_inj.mp e)

def price (i : Fin B.bids) := B.pay (B.proposal i)

theorem price_pos (i : Fin B.bids) : 0 < B.price i :=
  ((B.offer_iff _).mp (B.live i)).2

def stamp (x : EdgeRef b) : Fin B.resources :=
  ⟨(board B.M).idxOf x,Nat.lt_succ_of_le List.idxOf_le_length⟩

theorem stamp_eq {x y : EdgeRef b} (hx : x ∈ board B.M)
    (e : B.stamp x = B.stamp y) : x = y := by
  have eq : (board B.M).idxOf x = (board B.M).idxOf y := congrArg Fin.val e
  have h := List.idxOf_lt_length_of_mem hx
  have h' := List.getElem_idxOf h
  exact h'.symm.trans ((getElem_congr_idx eq).trans (List.getElem_idxOf (eq ▸ h)))

def net : Nibble.Hypergraph B.resources B.bids where
  support i := (refs (B.proposal i)).map B.stamp
  vertexNodup i := by
    have sub := refs_subset (((B.offer_iff _).mp (B.live i)).1)
    exact nodup_key (refs_simple _) (fun _ hx _ _ eq => B.stamp_eq (sub hx) eq)
  present i := by simp [refs,colours]

theorem rank (i : Fin B.bids) : (B.net.support i).length = 3 := by
  simp [net,refs,colours]

theorem locate (i : Fin B.bids) (x : EdgeRef b) :
    B.stamp x ∈ B.net.support i ↔ x ∈ refs (B.proposal i) := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    exact B.stamp_eq (refs_subset (((B.offer_iff _).mp (B.live i)).1) hy) eq ▸ hy
  · intro h; exact List.mem_map_of_mem h

theorem identify {i j : Fin B.bids} {x y : Fin B.resources} (ne : x ≠ y)
    (x₁ : x ∈ B.net.support i) (x₂ : x ∈ B.net.support j)
    (y₁ : y ∈ B.net.support i) (y₂ : y ∈ B.net.support j) : i = j := by
  obtain ⟨e,a,rfl⟩ := List.mem_map.mp x₁
  obtain ⟨f,p,rfl⟩ := List.mem_map.mp y₁
  exact B.proposal_inj (determine (fun eq => ne (congrArg B.stamp eq)) a
    ((B.locate j _).mp x₂) p ((B.locate j _).mp y₂))

theorem dimension : B.resources = 3*(B.M.length*B.M.length)+1 := by
  rw [resources,board,grid_size,grid_size];rfl

end Book
end BHPT.PathCase.Engine.Round
