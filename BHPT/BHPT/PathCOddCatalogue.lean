module
public import BHPT.PathCOddEdgeBill

@[expose] public section

/-! Concatenate the three real odd-job families without renaming guest
or crop IDs. The only fresh name is the chronological work serial. -/
namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge

variable {b m n p q : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
    {C : Plans BP} {A : Exterior C b}

def append (N : Fin n→Named A) (P : Fin p→Named A) : Fin (n+p)→Named A :=
  Fin.addCases N P

private theorem values (N : Fin n→Named A) (P : Fin p→Named A) :
    List.ofFn (append N P) = List.ofFn N ++ List.ofFn P := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact Fin.addCases_left i
  · apply congrArg List.ofFn
    funext i
    exact Fin.addCases_right i

theorem unique (N : Fin n→Named A) (P : Fin p→Named A)
    (left : ∀ {i j},(N i).addr.1=(N j).addr.1→i=j)
    (right : ∀ {i j},(P i).addr.1=(P j).addr.1→i=j)
    (apart : ∀ i j,(N i).addr.1≠(P j).addr.1) :
    ∀ {i j},(append N P i).addr.1=(append N P j).addr.1→i=j := by
  intro i j
  refine Fin.addCases (motive:=fun i => (append N P i).addr.1=(append N P j).addr.1→i=j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j => (append N P (i.castAdd p)).addr.1=(append N P j).addr.1→i.castAdd p=j) ?_ ?_ j
    · intro j h
      simp only [append,Fin.addCases_left] at h
      rw [left h]
    · intro j h
      simp only [append,Fin.addCases_left,Fin.addCases_right] at h
      exact False.elim (apart i j h)
  · intro i
    refine Fin.addCases (motive:=fun j => (append N P (i.natAdd n)).addr.1=(append N P j).addr.1→i.natAdd n=j) ?_ ?_ j
    · intro j h
      simp only [append,Fin.addCases_left,Fin.addCases_right] at h
      exact False.elim (apart j i h.symm)
    · intro j h
      simp only [append,Fin.addCases_right] at h
      rw [right h]

def edgeBill (N : Fin n→Named A) := (List.ofFn N).flatMap (fun a => a.menu.heldEdges)
def siteBill (N : Fin n→Named A) (o : Fin (hostOrder b)) :=
  (List.ofFn N).flatMap (fun a => a.offFixed o)

theorem edge_eq (N : Fin n→Named A) : Work.plannedEdges (Named.works A N)=edgeBill N := by
  simp only [Work.plannedEdges,Named.works,edgeBill]
  rw [show List.ofFn N=(List.finRange n).map N by simp [List.finRange,Function.comp_def],List.flatMap_map,List.flatMap_map]
  rfl

theorem sites_eq (N : Fin n→Named A) (o : Fin (hostOrder b)) :
    (Work.plannedSites (Named.works A N)).filter (· != o)=siteBill N o := by
  simp only [Work.plannedSites,Named.works,siteBill,List.filter_flatMap]
  rw [show List.ofFn N=(List.finRange n).map N by simp [List.finRange,Function.comp_def],List.flatMap_map,List.flatMap_map]
  rfl

theorem edge_append (N : Fin n→Named A) (P : Fin p→Named A) :
    edgeBill (append N P)=edgeBill N++edgeBill P := by simp [edgeBill,values,List.flatMap_append]

theorem site_append (N : Fin n→Named A) (P : Fin p→Named A) (o : Fin (hostOrder b)) :
    siteBill (append N P) o=siteBill N o++siteBill P o := by simp [siteBill,values,List.flatMap_append]

theorem column_sites (N : Fin n→Named A) (o x : Fin (hostOrder b)) (away : x≠o) :
    column (Work.plannedSites (Named.works A N)) x=column (siteBill N o) x := by
  rw [←sites_eq]
  unfold column
  rw [List.countP_filter]
  apply congrArg (fun f => (Work.plannedSites (Named.works A N)).countP f)
  funext y
  by_cases h : y=x
  · simp [h,away]
  · simp [h]

theorem ofFn_flatMap_perm {α : Type} {n : Nat} (f g : Fin n→List α)
    (p : ∀ i,(f i).Perm (g i)) :
    (List.ofFn f).flatten.Perm (List.ofFn g).flatten := by
  rw [show List.ofFn f=(List.finRange n).map f by simp [List.finRange,Function.comp_def],
    show List.ofFn g=(List.finRange n).map g by simp [List.finRange,Function.comp_def]]
  induction List.finRange n with
  | nil => rfl
  | cons i L ih => exact (p i).append ih

end BHPT.PathCase.StageG.OddCatalogue
