module
public import BHPT.SmallCoreAssistedLargeRoster

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

inductive AuxKind where
  | single | cyclic | spread
  deriving DecidableEq

def EligibleSource.AuxiliaryCase.kind {T : Tree} {n b K q p J : Nat} {U : EligibleSource T n b K q}
    (c : U.AuxiliaryCase p J) : AuxKind :=
  match c with
  | .single _ _ _ => .single
  | .cyclic _ _ _ _ _ _ => .cyclic
  | .spread _ _ => .spread

/-- One fixed family of genuine post-peel source classes. The menu is
decided with these precise original source rosters, not a second set
of potentially incompatible auxiliary sites for the same guest. -/
structure AuxMenu (F : Fin w→Tree) (Z : List (Fin w)) (n b K q p J : Nat) where
  original : (x : Fin w) → x∈Z → EligibleSource (F x) n b K q
  selection : (x : Fin w) → (hx : x∈Z) → (original x hx).AuxiliaryCase p J

namespace AuxMenu
open Classical
variable {F : Fin w→Tree} {Z : List (Fin w)} {n b K q p J : Nat}
  (M : AuxMenu F Z n b K q p J)

noncomputable def from_original (S : (x : Fin w) → x∈Z → EligibleSource (F x) n b K q) :
    AuxMenu F Z n b K q p J :=
  ⟨S,fun x hx => Classical.choice ((S x hx).choose_auxiliary_case p J)⟩

noncomputable def kind (x : Fin w) : AuxKind :=
  if h : x∈Z then (M.selection x h).kind else .single

@[simp] theorem kind_at (x : Fin w) (h : x∈Z) : M.kind x=(M.selection x h).kind := by
  simp [kind,h]

noncomputable def labelList (k : AuxKind) :=
  Z.filter (fun x => decide (M.kind x=k))

theorem in_group (x : Fin w) (k : AuxKind) : x∈M.labelList k↔x∈Z ∧ M.kind x=k := by
  simp [labelList]

noncomputable def assisted :=
  (if (M.labelList .cyclic).length<J then M.labelList .cyclic else [])++
  (if 20*(M.labelList .spread).length<p then M.labelList .spread else [])

theorem assisted_inside : M.assisted⊆Z := by
  intro x h
  unfold assisted at h
  rcases List.mem_append.mp h with cy|sp
  · split at cy
    · exact ((M.in_group x .cyclic).mp cy).1
    · exact False.elim (List.not_mem_nil cy)
  · split at sp
    · exact ((M.in_group x .spread).mp sp).1
    · exact False.elim (List.not_mem_nil sp)

theorem assisted_nodup (nd : Z.Nodup) : M.assisted.Nodup := by
  unfold assisted
  split <;> split <;> (try simp only [List.nil_append,List.append_nil])
  · apply List.nodup_append.mpr
    refine ⟨nd.filter _,nd.filter _,?_⟩
    intro x hx y hy eq
    subst y
    exact AuxKind.noConfusion (((M.in_group x .cyclic).mp hx).2.symm.trans
      ((M.in_group x .spread).mp hy).2)
  · exact nd.filter _
  · exact nd.filter _
  · simp

theorem assisted_source (x : Fin w) (hx : x∈M.assisted) :
    ∃ U : EligibleSource (F x) n b K q,∀ u∈U.roster,tipCount (F x) u<p := by
  have xz := M.assisted_inside hx
  have notSingle : M.kind x≠.single := by
    unfold assisted at hx
    rcases List.mem_append.mp hx with cy|sp
    · split at cy
      · exact fun h => AuxKind.noConfusion (h.symm.trans ((M.in_group x .cyclic).mp cy).2)
      · exact False.elim (List.not_mem_nil cy)
    · split at sp
      · exact fun h => AuxKind.noConfusion (h.symm.trans ((M.in_group x .spread).mp sp).2)
      · exact False.elim (List.not_mem_nil sp)
  rw [M.kind_at x xz] at notSingle
  cases h : M.selection x xz with
  | single u mem cap => exact False.elim (notSingle (h.symm ▸ rfl))
  | cyclic l a b c d sm => exact ⟨M.original x xz,sm⟩
  | spread sm rare => exact ⟨M.original x xz,sm⟩

/-- Real mixed-tier assistance is at most p/9. When any original
auxiliary source fails the single test, its nonempty pile forces p>K. -/
theorem assisted_ratio (n0 : 0<n) (Jtiny : 100*J≤K) :
    9*M.assisted.length≤p := by
  by_cases empty : M.assisted=[]
  · simp [empty]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨U,cap⟩ := M.assisted_source x hx
  have ne : U.roster≠[] := by
    intro h
    have w := U.weight
    rw [h] at w
    simp [mass] at w
    omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
  have kp : K<p := Nat.lt_of_le_of_lt (U.bounds u hu).1 (cap u hu)
  unfold assisted
  rw [List.length_append]
  split <;> split <;> (try simp only [List.length_nil,Nat.add_zero,Nat.zero_add]) <;> omega

end AuxMenu
end BHPT.SmallCore.ExceptionalSelected
