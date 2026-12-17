module
public import BHPT.PathChestSlotWindow

@[expose] public section

/-! Reduction to Quasi5,6,8-style counts, all evaluated on the same
old graph, with no reference to the later random words. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


variable {d : Rat} {q : GuestScale} (H : QuasiCells E d q)
  (e : Edge (hostOrder b)) (member : e∈G.edges)

include H member in
theorem core_from_cells : Near (supportCore E e) q.window.eligible q.window.eligibleErr := by
  have y := H.masks e member
  rw [eligible_jobs]
  exact (dense_near (pairGuests E e) (fun s => ((jobsAt E s).length:Rat))
    (fun s hs => H.jobs s ((pair_guests_iff E e s).mp hs).2.2) y.up q.jobErr0).combine (y.scale q.jobs0)

include H member in
theorem anchors_from_cells : Near (supportPins E e) q.window.anchors q.window.anchorErr := by
  have a : G.Adj e.low e.high := ⟨e,member,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨p,r⟩ := H.ends _ _ a
  obtain ⟨s,t⟩ := H.ends _ _ (G.adj_symm a)
  rw [eligible_pins]
  simp only [GuestScale.window]
  constructor <;> grind only

include H member in
theorem hits_from_cells : Near (supportDrift E e d) 0 q.window.hitsErr := by
  have u := q.hitErr0
  rw [eligible_drift,←Rat.zero_mul ((pairGuests E e).length:Rat)]
  refine dense_near _ _ ?_ (H.masks e member).up ?_
  · intro s hs
    obtain ⟨x,y,ne⟩ := (pair_guests_iff E e s).mp hs
    obtain ⟨a,c⟩ := H.hits s ne e.low x
    obtain ⟨r,t⟩ := H.hits s ne e.high y
    unfold guestDiscrepancy
    constructor <;> grind only
  · grind only

include H in
theorem raw_from_cells :
    BeforeWords E d q.window :=
  ⟨anchors_from_cells E H,core_from_cells E H,hits_from_cells E H⟩

end BHPT.PathCase.StageG
