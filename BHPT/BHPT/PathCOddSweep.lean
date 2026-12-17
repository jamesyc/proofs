module
public import BHPT.PathCOddNamed
public import BHPT.PathCaseCNamers
public import BHPT.PathCaseOddPaid
public import BHPT.PathChestSweepBinding

@[expose] public section

/-! The Hall selection of odd edges and the bounded menu sweep refer to the
same genuine guest and crop labels. The resulting physical graph contains
no edge incident to the special host. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m r : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

theorem named_odd_sweep
    (J : OddRow m) {free : Fin m → Fin (hostOrder b) → Bool}
    (P : J.OddReceipt A.residual L.special free)
    (R : Fin r → Named A) (d : CropAddress C)
    (noRepeat : ∀ {i k},(R i).addr=(R k).addr→i=k)
    (held : ∀ a : J.Role, ∃ i,P.edge a ∈ (R i).menu.heldEdges)
    (named : ∀ i (h : i∈OddActual.anchored A L.special), ∃ q,
      (R q).addr=(⟨i,(OddActual.uniqueTip A L.special i h).1⟩ : CropAddress C))
    (ignore : List (Fin (hostOrder b))) (cap fixed edges rows hot maxLen : Nat)
    (input : Work.Input (Named.works A R) ignore cap fixed edges rows hot maxLen) :
    ∃ S : Sweep A,
      (∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special → e∈S.edges) ∧
      (∀ a,startAt A a=L.special ∨ stopAt A a=L.special → a∈S.before) ∧
      S.before=(List.finRange r).map (fun i => (R i).addr) ∧
      ∀ x,column (visits (Work.entries S.bills)) x≤cap+column (Work.plannedSites (Named.works A R)) x := by
  let names := Named.bind A R d noRepeat
  obtain ⟨S,w,address,capProof⟩ := Sweep.run names ignore cap fixed edges rows hot maxLen input
  have before : S.before=(List.finRange r).map (fun i => (R i).addr) := by
    rw [address]
    unfold Named.works
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left (fun i _ => Named.owner_at A R d i)
  refine ⟨S,?_,S.special_from_named (L:=L) ?_,before,capProof⟩
  · intro e he hor
    have ho : e∈OddRow.oddEdges A.residual L.special := by
      apply List.mem_filter.mpr
      exact ⟨he,decide_eq_true (hor.elim (fun h => .inl h.symm) (fun h => .inr h.symm))⟩
    obtain ⟨a,rfl⟩ := P.every_odd_edge ho
    obtain ⟨i,hi⟩ := held a
    apply S.paid
    rw [w]
    exact List.mem_flatMap.mpr
      ⟨(R i).work A i.val,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,hi⟩
  · intro i h
    obtain ⟨q,eq⟩ := named i h
    rw [before]
    exact List.mem_map.mpr ⟨q,List.mem_finRange _,eq⟩

end BHPT.PathCase.StageG
