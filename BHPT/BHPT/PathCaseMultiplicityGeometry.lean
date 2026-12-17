module
public import BHPT.PathCaseMultiplicityCandidates
public import BHPT.PathCaseP2CanonicalSpurs

@[expose] public section

/-! Distinct real requests realizing one unordered pair are in distinct
guest rows. Their two original endpoint atoms are distinct by cropping,
not by treating their final accepted placements as independent. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge
variable {g K w l v : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))

theorem tip_row_distinct
    (x : (i : Fin g)→Fin (W.family i).order→Fin v)
    (inj : ∀ i a b,x i a=x i b→a=b) (u z : Tip C)
    (row : u.1.1=z.1.1)
    (eq : x (site C u).1 (site C u).2=x (site C z).1 (site C z).2) : u=z := by
  apply site_injective C
  obtain ⟨⟨i,u⟩,b⟩ := u
  obtain ⟨⟨j,z⟩,d⟩ := z
  change i=j at row
  subst j
  exact congrArg (fun k : Fin (W.family i).order => (⟨i,k⟩ : AtomDecomposition.Site W.family)) (inj i _ _ eq)

def ticketOpp (b : Bool) := !b

theorem hit_ticket_different_guest
    (x : (i : Fin g)→Fin (W.family i).order→Fin v)
    (inj : ∀ i a b,x i a=x i b→a=b) (t r : Ticket C)
    (b d : Bool) (diff : t≠r)
    (eq : x (site C (t,b)).1 (site C (t,b)).2=x (site C (r,d)).1 (site C (r,d)).2) :
    t.1≠r.1 := by
  intro same
  exact diff (congrArg Prod.fst (tip_row_distinct C x inj (t,b) (r,d) same eq))

theorem hit_ticket_different_atom (I : S.D.Installed v)
    (x : (i : Fin g)→Fin (W.family i).order→Fin v)
    (inj : ∀ i a b,x i a=x i b→a=b) (t r : Ticket C)
    (b d b₁ d₁ : Bool) (diff : t≠r)
    (eq : x (site C (t,b)).1 (site C (t,b)).2=x (site C (r,d)).1 (site C (r,d)).2) :
    (S.locator C high ok (t,b₁)).1≠(S.locator C high ok (r,d₁)).1 := by
  intro same
  have e := S.tip_guest C high ok I (t,b₁)
  have f := S.tip_guest C high ok I (r,d₁)
  rw [same] at e
  exact hit_ticket_different_guest C x inj t r b d diff eq (e.symm.trans f)

end BHPT.AtomPrep.Parity.Program
