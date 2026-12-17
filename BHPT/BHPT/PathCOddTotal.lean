module
public import BHPT.PathCCommonFinish
public import BHPT.PathCOddFromCrops
public import BHPT.PathCOddOpposite
public import BHPT.PathCOddHallPaper

@[expose] public section

/-! Preserve the actual number of paths already spent in C.1 from
the immutable odd-route catalogue, for the combined C sweep cap. -/
namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge
variable {b m q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {raw : Fin m→Fin (hostOrder b)→Bool}
variable (J : OddRow m) (P : J.OddReceipt A.residual L.special raw)

include P in
theorem realize_from_crops_total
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
      (∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b)) ∧
      S.before.length≤hostOrder b := by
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
  have paidCard : S.before.length≤hostOrder b := by
    have e := congrArg List.length owners
    simp only [List.length_map,List.length_append] at e
    omega
  refine ⟨S,odd,anch,?_,?_,cap,paidCard⟩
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
