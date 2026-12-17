module
public import BHPT.BinaryFractionalFrame
public import BHPT.AtomBulkFinishCutoff

@[expose] public section

namespace BHPT.Binary

open Nibble

def binaryFrameCutoff (M ε : Rat) := max (matchingLogCut 1) (matchingCutoff 3 1 8 1 1 1 M ε)

/-- Concrete rank-three ticket rounding. Its uniform threshold is
independent of the actual number of guests, edges, and legal triples. -/
theorem round_binary_frame_at_cutoff (M ε : Rat) (M0 : 0≤M) (ε0 : 0<ε) :
    ∀ v≥binaryFrameCutoff M ε,∀ {g : Nat} (Q : List (Request v g)) (A : List (Directed v))
      (allow reserve : Fin g×Fin v→Bool) (T : List (Ticket v g)) (a : Fin T.length→Rat),
      Q.Nodup → A.Nodup → T.Nodup → g≤2*v →
      (∀ x,load Q Prod.fst x=load A Prod.fst x) →
      (∀ e,0≤a e ∧ a e≤M/(v:Rat)) →
      (∀ x,rowStock (initial (ticketHypergraph T)) x a≤1) →
      ∃ S : State (ticketHypergraph T),∀ j∈everyLabel Q A,
        Box (actualTest S (initializedTicketTest T Q A allow reserve a j)-
          referenceTest (initializedTicketTest T Q A allow reserve a j)) (ε*(v:Rat)) := by
  have h := fractional_matching_at_cutoff 3 1 8 (by decide) 1 1 1 M ε
    Rat.le_refl (by decide) (by decide) M0 ε0
  have huge := matchingLogCut_spec 1
  intro v hv g Q A allow reserve T a qND aND tND guests balance weights cap
  have lg := (huge v (Nat.le_trans (Nat.le_max_left ..) hv)).1
  have v2 : 2≤v := by have h := Nat.log2_le_self v; omega
  have weight0 e := (weights e).1
  have M' : 0≤M/(v:Rat) := Rat.mul_nonneg M0
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
  have pair := ticket_pair_bound T tND a (M/(v:Rat)) M' (fun e => (weights e).2)
  have root : (v.log2:Rat)^3≤(v:Rat) := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (log_cube v lg)
  have pp : 0<(v.log2:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr (by omega))
  have pair' x y := Rat.le_trans (pair x y) (div_le_of_denominator M0 pp root)
  let f := initializedTicketTest T Q A allow reserve a
  let U j := testSites (f j)
  obtain ⟨S,_,precise⟩ := h v (Nat.le_trans (Nat.le_max_right ..) hv) (ticketHypergraph T) a (everyLabel Q A) f U
    (ticketHypergraph_rank T) (ticket_tests_certificate T Q A allow reserve a qND aND weight0 cap)
    weight0 cap pair' (fun j _ => by
      have h := terminal_test_budget T Q A allow reserve a qND aND balance j
      simp only [Rat.one_mul]
      exact ⟨Rat.natCast_le_natCast.mpr h.1,Rat.natCast_le_natCast.mpr h.2⟩)
    (terminal_many_budget T Q A allow reserve a qND aND balance guests v2 weight0 cap)
  exact ⟨S,precise⟩

end BHPT.Binary

namespace BHPT.Leaf

open Binary Nibble

/-- A normalized rank-three frame with legal tickets and strict test
margins now implies the actual graph-packing conclusion. In particular,
the matching and all switch witnesses are constructed by the theorem,
not assumed as another input. Constructing such a frame from the raw
S hypotheses is a separate upstream obligation. -/
theorem finish_fractional_ticket_frame_at_cutoff (M ε : Rat) (M0 : 0≤M) (ε0 : 0<ε) :
    ∀ n, binaryFrameCutoff M ε≤hostOrder n→∀ {m : Nat} {F : Family m}
      (P : Frames F (hostOrder n)) (A : List (Directed (hostOrder n)))
      (allow reserve : Fin m×Fin (hostOrder n)→Bool) (T : List (Ticket (hostOrder n) m))
      (a : Fin T.length→Rat) (H U : Nat),
      A.Nodup → T.Nodup → m≤2*hostOrder n → 0<U →
      (∀ t∈T,t.request∈requests P ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false) →
      (∀ x,load (requests P) Prod.fst x=load A Prod.fst x) →
      Compatible P allow → LeafEdges P → (oldNames P).Nodup →
      (A.map Orientation.name).Nodup → (∀ e∈oldNames P,e∉A.map Orientation.name) →
      (∀ e,0≤a e ∧ a e≤M/(hostOrder n:Rat)) →
      (∀ x,rowStock (initial (ticketHypergraph T)) x a≤1) →
      (∀ k∈everyLabel (requests P) A, marginDirection k (ε*(hostOrder n:Rat))
        (referenceTest (initializedTicketTest T (requests P) A allow reserve a k))
        (testThreshold (hostOrder n) H U k)) →
      Nonempty (Packing n F) := by
  have h := round_binary_frame_at_cutoff M ε M0 ε0
  intro n big m F P A allow reserve T a H U aND tND guests U0 legal balance compatible leafEdges
    oldDistinct restDistinct disjoint weights cap margins
  obtain ⟨S,ss⟩ := h (hostOrder n) big (requests P) A allow reserve T a (requests_nodup P)
    aND tND guests balance weights cap
  exact finish_rounded_ticket_tests P A aND allow reserve T legal balance compatible leafEdges oldDistinct
    restDistinct disjoint H U U0 a _ S margins ss

end BHPT.Leaf
