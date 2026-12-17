module
public import BHPT.PathCOddHallPaper

@[expose] public section

/-! Reserve the entire passing batch and precisely those J₀ rows not
already served by the anchored or passing lists, from the actual
per-guest original crops. -/
namespace BHPT.PathCase.OddRow
open BHPT.SmallCore CPrecharge StageG

variable {b m q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (J : OddRow m)

def uncovered (J0 : List (Fin m)) :=
  Hall.without J0 (J.anchored++J.passing)

theorem uncovered_mem (J0 : List (Fin m)) (i : Fin m) :
    i∈J.uncovered J0 ↔ i∈J0 ∧ i∉J.anchored ∧ i∉J.passing := by
  simp [uncovered,List.mem_append,not_or]

def selected (J0 : List (Fin m)) := J.passing++J.uncovered J0

theorem selected_nd (J0 : List (Fin m)) (nd : J0.Nodup) :
    (J.selected J0).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨J.passDistinct,Hall.without_nodup nd,?_⟩
  intro i hi j hj e
  subst j
  exact ((J.uncovered_mem J0 i).mp hj).2.2 hi

theorem selected_noAnchor (J0 : List (Fin m)) (i : Fin m) (h : i∈J.selected J0) :
    i∉J.anchored := by
  rcases List.mem_append.mp h with h|h
  · exact fun e => J.separate i e h
  · exact ((J.uncovered_mem J0 i).mp h).2.1

def fromCrops (J0 : List (Fin m)) (nd : J0.Nodup)
    (same : J.anchored=OddActual.anchored A L.special)
    (wide : ∀ i∈J.selected J0,q≤(C i).count) : OddReserve A L (J.passing.length+(J.uncovered J0).length) q where
  guest i := (J.selected J0).get (Fin.cast List.length_append.symm i)
  injective {i k} h := by
    apply Fin.ext
    exact (J.selected_nd J0 nd).eq_of_getElem_eq (Fin.cast List.length_append.symm _).isLt
      (Fin.cast List.length_append.symm _).isLt h
  crop i j :=
    let a := (J.selected J0).get (Fin.cast List.length_append.symm i)
    j.castLE (wide a (List.get_mem ..))
  distinct _ {i k} e := by
    have eq := congrArg Fin.val e
    exact Fin.ext eq
  away := by
    intro i k
    let a := (J.selected J0).get (Fin.cast List.length_append.symm i)
    let j := k.castLE (wide a (List.get_mem ..))
    have safe : a∉OddActual.anchored A L.special := by
      rw [←same]
      exact J.selected_noAnchor J0 a (List.get_mem ..)
    exact ⟨fun h => safe ((OddActual.anchored_mem A _ _).mpr ⟨(j,false),h⟩),
      fun h => safe ((OddActual.anchored_mem A _ _).mpr ⟨(j,true),h⟩)⟩

theorem fromCrops_passing (J0 : List (Fin m)) (nd : J0.Nodup)
    (same : J.anchored=OddActual.anchored A L.special)
    (wide : ∀ i∈J.selected J0,q≤(C i).count) (i : Fin J.passing.length) :
    (J.fromCrops J0 nd same wide).guest (i.castAdd (J.uncovered J0).length)=J.passing.get i := by
  change (J.passing++J.uncovered J0)[i.val]=J.passing.get i
  rw [List.getElem_append_left i.isLt]
  rfl

theorem fromCrops_uncovered_eq (J0 : List (Fin m)) (nd : J0.Nodup)
    (same : J.anchored=OddActual.anchored A L.special)
    (wide : ∀ i∈J.selected J0,q≤(C i).count) (i : Fin (J.uncovered J0).length) :
    (J.fromCrops J0 nd same wide).guest (i.natAdd J.passing.length)=(J.uncovered J0).get i := by
  change (J.passing++J.uncovered J0)[J.passing.length+i.val]=(J.uncovered J0).get i
  rw [List.getElem_append_right (by omega)]
  apply congrArg (fun j : Fin (J.uncovered J0).length => (J.uncovered J0).get j)
  apply Fin.ext
  simp

theorem fromCrops_uncovered (J0 : List (Fin m)) (nd : J0.Nodup)
    (same : J.anchored=OddActual.anchored A L.special)
    (wide : ∀ i∈J.selected J0,q≤(C i).count) (i : Fin (J.uncovered J0).length) :
    (J.fromCrops J0 nd same wide).guest (i.natAdd J.passing.length)∉J.anchored++J.passing := by
  rw [J.fromCrops_uncovered_eq J0 nd same wide]
  exact (Hall.mem_without.mp (List.get_mem ..)).2

theorem paid_owners_nodup (J0 : List (Fin m)) (nd : J0.Nodup) :
    (J.anchored++J.passing++J.uncovered J0).Nodup := by
  rw [List.append_assoc]
  exact List.nodup_append.mpr ⟨J.anchorDistinct,J.selected_nd J0 nd,
    fun _ h _ m eq => J.selected_noAnchor J0 _ m (eq ▸ h)⟩

end BHPT.PathCase.OddRow

namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge
variable {b m q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {raw : Fin m→Fin (hostOrder b)→Bool}
variable (J : OddRow m) (P : J.OddReceipt A.residual L.special raw)

include P in
theorem realize_from_crops
    (same : J.anchored=OddActual.anchored A L.special)
    (J0 : List (Fin m)) (nd : J0.Nodup) (roster : List (Fin m)) (host : roster.length≤hostOrder b)
    (subA : J.anchored⊆roster) (subP : J.passing⊆roster) (sub0 : J0⊆roster)
    (supply : ∀ i∈roster,q≤(C i).count)
    (passFree : ∀ i : Fin J.passing.length,raw (J.passing.get i) L.special=true)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (d : CropAddress C)
    (wide : 1+2*(12*oddRadius (hostOrder b))<q)
    (oppCap : ∀ x, column (List.ofFn (fun i => opposite J (L:=L) (A:=A) i
      (fun k => same ▸ (List.get_mem J.anchored k)))) x + 1 ≤ oddRadius (hostOrder b))
    (den : Nat) (d0 : 0<den) (large : (400*den)^2≤hostOrder b)
    (rowB : ∀ a : Fin m,∀ X : List (Fin (hostOrder b)),
      X.Nodup→X.length≤2→(∀ x∈X,x≠L.special)→
      hostOrder b ≤ den * (PathMenu.eligible (k:=0) A.residual (fun _ => raw a) 0 X).length) :
    ∃ S : Sweep A,
      (∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges) ∧
      (∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before) ∧
      (∀ i,column (S.before.map Sigma.fst) i≤1) ∧
      (∀ i∈J0,column (S.before.map Sigma.fst) i=1) ∧
      ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b) := by
  have subSel : J.selected J0 ⊆ roster := by
    intro x h
    exact (List.mem_append.mp h).elim (fun h => subP h) (fun h => sub0 (Hall.mem_without.mp h).1)
  have sub : (J.anchored++J.passing++J.uncovered J0) ⊆ roster := by
    rw [List.append_assoc]
    exact fun i h => (List.mem_append.mp h).elim (fun h => subA h) (fun h => subSel h)
  have rows : J.anchored.length+(J.passing.length+(J.uncovered J0).length)≤hostOrder b := by
    have h := (J.paid_owners_nodup J0 nd).length_le_of_subset sub
    simp only [List.length_append] at h
    omega
  let R := J.fromCrops (A:=A) (L:=L) J0 nd same (fun i h => supply i (subSel h))
  obtain ⟨S,odd,anch,owners,cap⟩ := realize_exact J P same R
    (J.fromCrops_passing J0 nd same _) (J.fromCrops_uncovered J0 nd same _)
    passFree closed d rows wide oppCap den d0 large rowB
  have e : List.ofFn (fun i : Fin (J.uncovered J0).length => R.guest (i.natAdd J.passing.length))=
      J.uncovered J0 := by
    rw [show (fun i : Fin (J.uncovered J0).length => R.guest (i.natAdd J.passing.length))=
      (J.uncovered J0).get from funext (J.fromCrops_uncovered_eq J0 nd same _)]
    exact List.ofFn_getElem
  rw [e] at owners
  have exactOwners := J.paid_owners_nodup J0 nd
  refine ⟨S,odd,anch,?_,?_,cap⟩
  · intro i
    rw [owners]
    exact DHall.column_one exactOwners i
  · intro i h
    rw [owners]
    have one := DHall.column_one exactOwners i
    have atLeast : i∈J.anchored++J.passing++J.uncovered J0 := by
      by_cases paid : i∈J.anchored++J.passing
      · exact List.mem_append_left _ paid
      · exact List.mem_append_right _ (Hall.mem_without.mpr ⟨h,paid⟩)
    have pos : 0<column (J.anchored++J.passing++J.uncovered J0) i :=
      List.countP_pos_iff.mpr ⟨i,atLeast,by simp⟩
    omega

end BHPT.PathCase.StageG.OddCatalogue
