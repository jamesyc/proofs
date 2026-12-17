module
public import BHPT.SmallCoreAssistedPeelStar

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Preserve the original exceptional host label as the source identifier;
each removal carries an actual rooted original-leaf embedding. The
threshold is tested before decrement and never stops just because the
remainder has become small. -/
inductive PeelRun (F : Fin w → Tree) (P : List (Fin w)) :
    List (Fin w) → List (Fin w) → List (Edge w) → Type
  | stop {L} (closed : ∀ x∈L,∀ u : Fin (F x).order,
      (withheldLeaves (F x).graph u).length<L.length+P.length) :
      PeelRun F P L L []
  | remove {L Z D} (x : Fin w) (active : x∈L)
      (S : PeelStar (F x) x (L.erase x++P))
      (enough : L.length+P.length≤(withheldLeaves (F x).graph S.root).length)
      (next : PeelRun F P (L.erase x) Z D) :
      PeelRun F P L Z (S.paid++D)

/-- A peeled guest is planted at one of its actual maximum original
leaf piles. This is needed for the half-size cap of donor secondaries. -/
def PeelRun.Largest {F : Fin w→Tree} {P : List (Fin w)} :
    {L U : List (Fin w)} → {D : List (Edge w)} → PeelRun F P L U D → Prop
  | _,_,_,.stop _ => True
  | _,_,_,.remove x _ S _ tail =>
    (∀ u : Fin (F x).order,(withheldLeaves (F x).graph u).length≤
        (withheldLeaves (F x).graph S.root).length) ∧ tail.Largest

theorem build_peel_largest (F : Fin w → Tree) (P : List (Fin w)) (L : List (Fin w))
    (separate : (L++P).Nodup) :
    ∃ Z D,∃ E : PeelRun F P L Z D,E.Largest := by
  have go (k : Nat) : ∀ L : List (Fin w), L.length≤k→(L++P).Nodup→
      ∃ Z D,∃ E : PeelRun F P L Z D,E.Largest := by
    induction k with
    | zero =>
      intro L len _
      have e : L=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
      subst L
      exact ⟨[],[],.stop (by simp),by simp [PeelRun.Largest]⟩
    | succ k ih =>
      intro L len hn
      by_cases can : ∃ x∈L,∃ u : Fin (F x).order,
          L.length+P.length≤(withheldLeaves (F x).graph u).length
      · obtain ⟨x,hx,a,ha⟩ := can
        let kind := fun u : Fin (F x).order => (withheldLeaves (F x).graph u).length
        let all := List.finRange (F x).order
        have non : all≠[] := List.ne_nil_of_mem (List.mem_finRange a)
        let u := all.maxOn kind non
        have biggest (v : Fin (F x).order) : kind v≤kind u :=
          List.le_apply_maxOn_of_mem (List.mem_finRange v)
        have hu := Nat.le_trans ha (biggest a)
        change L.length+P.length≤(withheldLeaves (F x).graph u).length at hu
        have lND := (List.nodup_append.mp hn).1
        have m := List.length_erase_of_mem hx
        have z := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
        have small : (L.erase x).length≤k := by omega
        have nd : (L.erase x++P).Nodup :=
          (hn.sublist ((List.erase_sublist).append_right P))
        have outside : x∉L.erase x++P := by
          intro e
          rcases List.mem_append.mp e with a|b
          · exact (lND.mem_erase_iff.mp a).1 rfl
          · exact (List.nodup_append.mp hn).2.2 x hx x b rfl
        have stock : (L.erase x++P).length≤(withheldLeaves (F x).graph u).length := by
          simp only [List.length_append]; omega
        obtain ⟨S,same⟩ := realizePeelStar (F x) u x _ nd outside stock
        obtain ⟨Z,D,rest,maximum⟩ := ih _ small nd
        exact ⟨Z,S.paid++D,.remove x hx S (by rw [same]; exact hu) rest,
          (by exact And.intro (fun v => same.symm ▸ biggest v) maximum)⟩
      · exact ⟨L,[],.stop (by
          intro x hx u
          exact Nat.lt_of_not_ge (fun q => can ⟨x,hx,u,q⟩)),by simp [PeelRun.Largest]⟩
  exact go L.length L (Nat.le_refl _) separate

theorem build_peel (F : Fin w→Tree) (P L : List (Fin w)) (separate : (L++P).Nodup) :
    ∃ U D,Nonempty (PeelRun F P L U D) := by
  obtain ⟨U,D,S,_⟩ := build_peel_largest F P L separate
  exact ⟨U,D,⟨S⟩⟩

namespace PeelRun

variable {F : Fin w→Tree} {P L Z : List (Fin w)} {D : List (Edge w)}

protected theorem remain (R : PeelRun F P L Z D) : Z⊆L := by
  induction R with
  | stop => exact fun _ h => h
  | remove _ _ _ _ _ ih => exact fun _ h => List.erase_subset (ih h)

protected theorem closed (R : PeelRun F P L Z D) :
    ∀ x∈Z,∀ u : Fin (F x).order,
      (withheldLeaves (F x).graph u).length<Z.length+P.length := by
  induction R with
  | stop h => exact h
  | remove _ _ _ _ _ ih => exact ih

end PeelRun
end BHPT.SmallCore.Assisted
