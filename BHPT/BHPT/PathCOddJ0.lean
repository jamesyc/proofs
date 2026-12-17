module
public import BHPT.PathCOddOrdinary

@[expose] public section

/-! Reserve an entire J₀ batch from the measured catalogue. The package
contains the real named menus, exact original address IDs and endpoint
precharge for the first sweep. -/
namespace BHPT.PathCase.StageG.OddReserve
open BHPT.SmallCore CPrecharge OddMenuRecipe
variable {b m r q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (R : OddReserve A L r q)

theorem chooseOrdinary
    (raw : Fin m→Fin (hostOrder b)→Bool) (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (long : ∀ i k,2≤originalLength (R.address i k))
    (initial : List (Fin (hostOrder b))) (cap hot : Nat)
    (wide : 1+2*hot<q) (mass : initial.length+2*r<(hot+1)*cap)
    (bounded : ∀ x,column initial x≤cap) :
    ∃ f : Fin r→Fin q,∃ N : Fin r→Named A,
      (∀ i,(N i).addr=R.address i (f i)) ∧
      (∀ {i j},(N i).addr=(N j).addr→i=j) ∧
      (∀ i,(N i).menu.heldEdges=[]) ∧
      (∀ J∈Named.works A N,∀ i∈J.anchors.fixed,J.anchors.names i≠L.special) ∧
      ∀ x,column (initial++Work.plannedSites (Named.works A N)) x≤cap := by
  obtain ⟨f,names,paid⟩ := R.choose initial cap hot wide mass bounded
  let N (i : Fin r) := ordinaryNamed (R.sidesApart i (f i)) (long i (f i)) closed
  have eq (i : Fin r) : ((N i).work A i.val).fixedSites =
      [(R.ends i (f i)).1,(R.ends i (f i)).2] :=
    ordinary_fixed_sites _ _ closed _
  have planned : Work.plannedSites (Named.works A N)=R.debit f := by
    simp only [Work.plannedSites,Named.works,OddReserve.debit,charges,List.flatMap_map]
    exact congrArg List.flatten (List.map_congr_left (fun i _ => eq i))
  refine ⟨f,N,fun _ => rfl,fun h => names h,fun _ => ordinary_emptyHeld _ _ _,
    ?_,fun x => by rw [planned]; exact paid x⟩
  intro J hj i h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  have away := R.away k (f k)
  exact ordinary_clear_named _ _ closed _ L.special away.1 away.2 _ _ h rfl

end BHPT.PathCase.StageG.OddReserve
