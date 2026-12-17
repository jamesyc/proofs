module
public import BHPT.SmallCoreNormalize
public import BHPT.SmallCoreRegularCut

@[expose] public section

/-! Filter indexed guests by their original labels, retaining a
literal refinement and the exact subfamily sums. -/
namespace BHPT.SmallCore

def onNames (F : Family g) (L : List (Fin g)) : Family L.length :=
  fun i => F (L.get i)

theorem onNames_mass (F : Family g) (L : List (Fin g)) (val : Tree → Nat) :
    Series (fun i => val (onNames F L i)) = (L.map (val ∘ F)).sum := by
  unfold Series
  congr 1
  apply List.ext_getElem
  · simp
  · intro i a b
    simp [onNames, List.get_eq_getElem]

theorem onNames_total (F : Family g) (L : List (Fin g)) :
    totalEdges (onNames F L) = (L.map (Tree.size ∘ F)).sum :=
  onNames_mass F L Tree.size

theorem onNames_get_inj {L : List α} (nd : L.Nodup)
    {i j : Fin L.length} (eq : L.get i = L.get j) : i = j :=
  Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt eq)

def namedRefinement (F : Family g) (G : Family k) (names : Fin g → Fin k)
    (inj : ∀ {i j}, names i = names j → i = j)
    (cell : ∀ i, F i = G (names i)) : Refinement F G where
  target := names
  embed i := GuestEmbedding.changeCodomain (cell i) (GuestEmbedding.ident _)
  edgeInside i e h := (GuestEmbedding.changed_mem _ _ _).mpr (by
    simpa only [GuestEmbedding.map_ident] using h)
  separate := by
    rintro ⟨i,e⟩ ⟨j,f⟩ _ _ eq
    have nm : names i = names j := congrArg Sigma.fst eq
    have ij := inj nm
    subst j
    have ef := Leaf.map_edge_inj (GuestEmbedding.changeCodomain (cell i) (GuestEmbedding.ident _))
      (eq_of_heq (Sigma.mk.inj eq).2)
    exact congrArg (Sigma.mk i) ef

def FamilySplit.labels (p : Fin g → Bool) := (List.finRange g).filter p
abbrev FamilySplit.yes (F : Family g) (p : Fin g → Bool) := onNames F (FamilySplit.labels p)
abbrev FamilySplit.no (F : Family g) (p : Fin g → Bool) := onNames F (FamilySplit.labels fun i => !p i)

namespace FamilySplit

theorem always (p : Fin g → Bool) (i : Fin (labels p).length) :
    p ((labels p).get i) = true :=
  (List.mem_filter.mp (List.get_mem _ _)).2

theorem never (p : Fin g → Bool) (i : Fin (labels fun i => !p i).length) :
    p ((labels fun i => !p i).get i) = false := by
  have h := always (fun i => !p i) i
  simpa only [Bool.not_eq_true'] using h

theorem mass (F : Family g) (p : Fin g → Bool) (val : Tree → Nat) :
    Series (fun i => val (yes F p i)) + Series (fun i => val (no F p i)) =
      Series (fun i => val (F i)) := by
  repeat rw [onNames_mass]
  rw [← List.sum_append, ← List.map_append]
  have h := ((List.filter_append_perm p (List.finRange g)).map (val ∘ F)).sum_nat
  simpa only [labels, Series, List.finRange, List.map_ofFn, Function.comp_def] using h

theorem total (F : Family g) (p : Fin g → Bool) :
    totalEdges (yes F p) + totalEdges (no F p) = totalEdges F :=
  mass F p Tree.size

theorem no_mass (F : Family g) (p : Fin g → Bool) (val : Tree → Nat) :
    Series (fun i => val (no F p i)) =
      Series (fun i => if p i then 0 else val (F i)) := by
  rw [onNames_mass, labels, DegreeLedger.sum_filter_as_weight]
  simp only [List.finRange, List.map_ofFn, Series, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  cases p i <;> rfl

def sideNames (p : Fin g → Bool) :
    Fin ((labels p).length+(labels fun i => !p i).length) → Fin g :=
  Fin.addCases (labels p).get (labels fun i => !p i).get

theorem sideNames_cell (F : Family g) (p : Fin g → Bool) (j : Fin _) :
    F (sideNames p j) = Family.append (yes F p) (no F p) j := by
  induction j using Fin.addCases with
  | left i => simp [sideNames, Family.append, onNames]
  | right i => simp [sideNames, Family.append, onNames, Fin.addCases_right]

theorem sideNames_surj (p : Fin g → Bool) (i : Fin g) :
    ∃ j, sideNames p j = i := by
  cases h : p i with
  | true =>
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (show i ∈ labels p from List.mem_filter.mpr
        ⟨List.mem_finRange _, h⟩)
      exact ⟨j.castAdd _, by simpa only [sideNames, Fin.addCases_left] using hj⟩
  | false =>
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (show i ∈ labels (fun i => !p i) from
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h]⟩)
      exact ⟨j.natAdd _, by simpa only [sideNames, Fin.addCases_right] using hj⟩

noncomputable def slot (p : Fin g → Bool) (i : Fin g) : Fin ((labels p).length+(labels fun i => !p i).length) :=
  Classical.choose (sideNames_surj p i)

theorem names_slot (p : Fin g → Bool) (i : Fin g) : sideNames p (slot p i) = i :=
  Classical.choose_spec (sideNames_surj p i)

noncomputable def refinement (F : Family g) (p : Fin g → Bool) :
    Refinement F (Family.append (yes F p) (no F p)) :=
  namedRefinement F _ (slot p) (fun h => by simpa only [names_slot] using congrArg (sideNames p) h)
     (fun i => by simpa only [names_slot] using sideNames_cell F p (slot p i))

end FamilySplit
end BHPT.SmallCore
