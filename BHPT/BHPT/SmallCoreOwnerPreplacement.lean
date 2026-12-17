module
public import BHPT.SmallCoreOwnerDesign
public import BHPT.SmallCorePartial

@[expose] public section

/-! Turn the achieved owner incidences into actual independent
original-tree preplacements. Matching slot indices are literal. -/
namespace BHPT.SmallCore.DiffuseOwner

variable {b : Nat} {F : Family (b/100)}

structure IndependentSupply (F : Family (b/100)) where
  sites : ∀ i,List (Fin (F i).order)
  distinct : ∀ i,(sites i).Nodup
  independent : ∀ i {x y},x∈sites i→y∈sites i→¬(F i).graph.Adj x y
  enough : ∀ i,2000≤(sites i).length

namespace OwnerDesign
variable (D : OwnerDesign b)

def homes (i : Fin (b/100)) : List (Fin b) := ownerNeighbors D.trace b i

theorem homes_nodup (i : Fin (b/100)) : (D.homes i).Nodup :=
  (List.nodup_finRange _).filter _

theorem homes_mem (i : Fin (b/100)) (x : Fin b) : x∈D.homes i ↔ i∈row D.trace x := by
  simp [homes,ownerNeighbors]

variable (A : IndependentSupply F)

def chosenSites (i : Fin (b/100)) := (A.sites i).take (D.homes i).length

theorem chosenSites_length (i : Fin (b/100)) : (D.chosenSites A i).length=(D.homes i).length := by
  unfold chosenSites
  rw [List.length_take,Nat.min_eq_left]
  exact Nat.le_trans (D.capacity i) (A.enough i)

theorem chosenSites_nd (i : Fin (b/100)) : (D.chosenSites A i).Nodup :=
  (A.distinct i).sublist (List.take_sublist _ _)

theorem chosenSites_independent (i : Fin (b/100)) {x y : Fin (F i).order}
    (hx : x∈D.chosenSites A i) (hy : y∈D.chosenSites A i) : ¬(F i).graph.Adj x y :=
  A.independent i ((List.take_sublist _ _).subset hx) ((List.take_sublist _ _).subset hy)

def matchSite (i : Fin (b/100)) (s : Fin (D.chosenSites A i).length) : Fin b :=
  (D.homes i).get (Fin.cast (D.chosenSites_length A i) s)

noncomputable def map (i : Fin (b/100)) (x : Fin (F i).order) : Fin b := by
  classical
  exact if h : x∈D.chosenSites A i then
    D.matchSite A i (Classical.choose (List.mem_iff_get.mp h))
  else ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self _ _)⟩

theorem map_at (i : Fin (b/100)) (s : Fin (D.chosenSites A i).length) :
    D.map A i ((D.chosenSites A i).get s)=D.matchSite A i s := by
  classical
  have yes := List.mem_iff_get.mpr ⟨s,rfl⟩
  have eq := Classical.choose_spec (List.mem_iff_get.mp yes)
  have same : Classical.choose (List.mem_iff_get.mp yes)=s := by
    apply Fin.ext
    apply (D.chosenSites_nd A i).getElem_inj.mp
    simpa only [List.get_eq_getElem] using eq
  unfold map
  rw [dite_eq_left yes,same]

noncomputable def originalPreplacement (i : Fin (b/100)) :
    PartialEmbedding (F i).graph (Edge.graphComplete b) (D.chosenSites A i) where
  image := D.map A i
  injectiveOn := by
    intro x y hx hy eq
    obtain ⟨s,hs⟩ := List.mem_iff_get.mp hx
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp hy
    rw [←hs,←ht,D.map_at A,D.map_at A] at eq
    have same : s=t := by
      apply Fin.ext
      exact (D.homes_nodup i).getElem_inj.mp (by simpa only [matchSite,List.get_eq_getElem,Fin.val_cast] using eq)
    exact hs.symm.trans (by rw [same]; exact ht)
  adjacent := fun x y edge => False.elim (D.chosenSites_independent A i x y edge)

theorem occupied_exact (i : Fin (b/100)) (u : Fin b) :
    u∈(D.chosenSites A i).map (D.map A i) ↔ u∈D.homes i := by
  constructor
  · intro present
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp present
    obtain ⟨j,jm⟩ := List.mem_iff_get.mp xm
    rw [←jm,D.map_at A]
    exact List.mem_iff_get.mpr ⟨_,rfl⟩
  · intro present
    obtain ⟨s,h⟩ := List.mem_iff_get.mp present
    let j := Fin.cast (D.chosenSites_length A i).symm s
    exact List.mem_map.mpr ⟨_,List.mem_iff_get.mpr ⟨j,rfl⟩,by
      rw [D.map_at A]
      simpa [matchSite,j] using h⟩

theorem two_owner_protection (x y : Fin b) (ne : x≠y) :
    ((row D.trace x).filter fun i =>
      decide (y∈(D.chosenSites A i).map (D.map A i))).length≤2 := by
  have same : ((row D.trace x).filter fun i => decide (y∈(D.chosenSites A i).map (D.map A i)))=
      ((row D.trace x).filter fun i => decide (i∈row D.trace y)) := by
    apply List.filter_congr
    intro i _
    simp only [D.occupied_exact A i y,D.homes_mem]
  rw [same]
  exact D.codegree ne.symm

end OwnerDesign
end BHPT.SmallCore.DiffuseOwner
