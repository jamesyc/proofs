module
public import BHPT.SmallCorePartialColoring

@[expose] public section

/-! Ordered fans in a simple graph. A spoke's currently used color
is missing at the preceding spoke's endpoint. -/
namespace BHPT.SmallCore.Coloring

structure Fan (H : Graph w) (col : Edge w→Option (Fin k)) (center : Fin w)
    (hole : Edge w) (m : Nat) where
  edge : Fin (m+1) → Edge w
  first : edge 0=hole
  present : ∀ i,edge i∈H.edges
  spoke : ∀ i,endpoint (edge i) center
  distinct : ∀ {i j},edge i=edge j → i=j
  chain : ∀ i : Fin m, ∃ c,col (edge i.succ)=some c ∧ missing H col (tip center (edge i.castSucc)) c

variable {H : Graph w} {col : Edge w→Option (Fin k)} {center : Fin w} {hole : Edge w} {m : Nat}

namespace Fan

def singleton (inside : hole∈H.edges) (atCenter : endpoint hole center) : Fan H col center hole 0 where
  edge _ := hole
  first := rfl
  present _ := inside
  spoke _ := atCenter
  distinct := fun _ => Fin.ext (by omega)
  chain := fun i => Fin.elim0 i

def extend (F : Fan H col center hole m) (e : Edge w) (ec : Fin k)
    (ep : e∈H.edges) (es : endpoint e center) (fresh : ∀ i,F.edge i≠e)
    (ecol : col e=some ec) (free : missing H col (tip center (F.edge (Fin.last m))) ec) :
    Fan H col center hole (m+1) where
  edge := Fin.lastCases e F.edge
  first := by rw [← Fin.castSucc_zero,Fin.lastCases_castSucc,F.first]
  present := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ep
    | cast i => simpa only [Fin.lastCases_castSucc] using F.present i
  spoke := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using es
    | cast i => simpa only [Fin.lastCases_castSucc] using F.spoke i
  distinct := by
    intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h
        exact False.elim (fresh j h.symm)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h
        exact False.elim (fresh i h)
      | cast j =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (F.distinct h)
  chain := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      exact ⟨ec,by simpa only [show (Fin.last m).succ=Fin.last (m+1) from rfl,
        Fin.lastCases_last] using ecol,by simpa only [Fin.lastCases_castSucc] using free⟩
    | cast i =>
      simpa only [← Fin.castSucc_succ,Fin.lastCases_castSucc] using F.chain i

theorem count (F : Fan H col center hole m) : m+1≤H.edges.length := by
  let L := (List.finRange (m+1)).map F.edge
  have nd : L.Nodup :=
    List.Pairwise.map F.edge (fun _ _ ne eq => ne (F.distinct eq)) (List.nodup_finRange _)
  have sub : L⊆H.edges := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact F.present i
  simpa only [L,List.length_map,List.length_finRange] using nd.length_le_of_subset sub

theorem tip_distinct (F : Fan H col center hole m) {i j : Fin (m+1)}
    (e : tip center (F.edge i)=tip center (F.edge j)) : i=j :=
  F.distinct (tip_inj (F.spoke i) (F.spoke j) e)

def truncate (F : Fan H col center hole m) (l : Nat) (le : l≤m) :
    Fan H col center hole l where
  edge i := F.edge (i.castLE (by omega))
  first := F.first
  present i := F.present _
  spoke i := F.spoke _
  distinct := fun e => Fin.ext (congrArg (fun k : Fin (m+1) => k.val) (F.distinct e))
  chain i := by
    have h := F.chain (i.castLE le)
    exact h

end Fan

/-- Extend to a fan whose last missing color either is missing at
the center, or is seen on an earlier spoke. The finite bound comes
from the exact original edge roster, not a search oracle. -/
theorem close_fan (H : Graph w) (col : Edge w→Option (Fin k)) (center : Fin w)
    (hole : Edge w) (empty : col hole=none) (hp : hole∈H.edges) (hs : endpoint hole center)
    (degree : ∀ x,H.degree x<k) :
    ∃ m,∃ F : Fan H col center hole m,∃ c,
      missing H col (tip center (F.edge (Fin.last m))) c ∧
        (missing H col center c ∨ ∃ j : Fin m,col (F.edge j.succ)=some c) := by
  classical
  have loop (fuel : Nat) (m : Nat) (F : Fan H col center hole m)
      (stock : H.edges.length≤(m+1)+fuel) :
      ∃ m,∃ F : Fan H col center hole m,∃ c,
        missing H col (tip center (F.edge (Fin.last m))) c ∧
          (missing H col center c ∨ ∃ j : Fin m,col (F.edge j.succ)=some c) := by
    induction fuel generalizing m with
    | zero =>
      obtain ⟨c,ht⟩ := has_missing H col _ (degree _)
      by_cases missingC : missing H col center c
      · exact ⟨m,F,c,ht,.inl missingC⟩
      have blocked : ∃ e∈H.edges,endpoint e center ∧ col e=some c := by
        apply Classical.byContradiction
        intro h
        exact missingC (fun e ep hx ec => h ⟨e,ep,hx,ec⟩)
      obtain ⟨e,ep,ez,ec⟩ := blocked
      by_cases earlier : ∃ i,F.edge i=e
      · obtain ⟨i,he⟩ := earlier
        induction i using Fin.cases with
        | zero => rw [← he,F.first,empty] at ec; contradiction
        | succ j => exact ⟨m,F,c,ht,.inr ⟨j,he ▸ ec⟩⟩
      · have h := (F.extend e c ep ez (fun i he => earlier ⟨i,he⟩) ec ht).count
        omega
    | succ f ih =>
      obtain ⟨c,ht⟩ := has_missing H col _ (degree _)
      by_cases missingC : missing H col center c
      · exact ⟨m,F,c,ht,.inl missingC⟩
      have blocked : ∃ e∈H.edges,endpoint e center ∧ col e=some c := by
        apply Classical.byContradiction
        intro h
        exact missingC (fun e ep hx ec => h ⟨e,ep,hx,ec⟩)
      obtain ⟨e,ep,ez,ec⟩ := blocked
      by_cases earlier : ∃ i,F.edge i=e
      · obtain ⟨i,he⟩ := earlier
        induction i using Fin.cases with
        | zero => rw [← he,F.first,empty] at ec; contradiction
        | succ j => exact ⟨m,F,c,ht,.inr ⟨j,he ▸ ec⟩⟩
      · exact ih (m+1) (F.extend e c ep ez (fun i he => earlier ⟨i,he⟩) ec ht) (by omega)
  exact loop H.edges.length 0 (Fan.singleton hp hs) (by omega)

end BHPT.SmallCore.Coloring
