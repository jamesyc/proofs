module
public import BHPT.PathChestMatchRoutes

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

variable (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns)

namespace Staged

theorem reverse {P : Staged J L S M H k} {D : Run H k}
    (t : Covers q R P D) : Covers q R P D.reverse := by
  constructor
  · intro x hx
    obtain ⟨i,hi,hi',e⟩ := hx
    apply t.site
    refine ⟨i.rev,?_,?_,e⟩ <;> simp only [Fin.val_rev] <;> omega
  · exact fun x h => t.edge x (D.reverse_edges.mem_iff.mp h)

/-- Orient the completed eleven-edge run, not the middle piece.
The sign selected on either J0 or J1 is independent of the
index order of the path in its original guest. -/
theorem represent (sub : G.edges ⊆ H.edges) (P : Staged J L S M H k)
    (x y : Fin (hostOrder b)) (a : aligned P.first P.last x y) :
    ∃ D : Run H k, D.site 0 = x ∧ D.site (Fin.last k) = y ∧ Covers q R P D := by
  obtain ⟨D,o,T⟩ := unaligned q R sub P
  rcases aligned.trans o a with h|h
  · exact ⟨D,h.1,h.2,T⟩
  · refine ⟨D.reverse,?_,?_,reverse q R T⟩
    · simpa only [Run.reverse,Fin.rev_zero] using h.2
    · simpa only [Run.reverse,Fin.rev_last] using h.1

end Staged
variable {m : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}

/-- All obligations on earlier paths are stated on the pre-F
stock: slot membership and edge exclusion, not future assignments. -/
structure EFrame (J : FProgram (hostOrder b) g n) (L : SideLayout b)
    (S : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (G : Graph (hostOrder b)) (A : Exterior C b) where
  sub : G.edges ⊆ A.residual.edges
  route : ∀ i a, Staged J L S M A.residual ((C i).kind a).length
  ends : ∀ i a, aligned (route i a).first (route i a).last
    (A.image i (((C i).request a).site 0))
    (A.image i (((C i).request a).site (Fin.last ((C i).kind a).length)))
  coherent : ∀ i a c u w, (route i a).key = some u → (route i c).key = some w →
    ownerE J u = ownerE J w
  distinct : ∀ (a c : CropAddress C) u,
    (route a.1 a.2).key = some u → (route c.1 c.2).key = some u → a=c
  fixed_old : ∀ i a x, ¬(C i).cutInterior x → ¬(route i a).stored (A.image i x)
  fixed_new : ∀ i a c x, a ≠ c → (route i a).stored x → ¬(route i c).stored x
  blocked_old : ∀ i a u x, (route i a).key = some u → ¬(C i).cutInterior x →
    blockedE J M u (A.image i x)
  blocked_new : ∀ i a c u x, (route i a).key = some u →
    (route i c).stored x → blockedE J M u x
  apart : ∀ (a c : CropAddress C) e, a≠c →
    e∈(route a.1 a.2).storedEdges → e∉(route c.1 c.2).storedEdges
  untouched : ∀ i a e, e∈(route i a).storedEdges → e∉G.edges

end BHPT.PathCase.StageG
