module
public import BHPT.SmallCoreAssistedClosedPay

@[expose] public section

namespace BHPT.SmallCore.Assisted

theorem noLoops_append {D F : DirectedSystem w} (a : noLoops D) (b : noLoops F) :
    noLoops (D++F) := fun _ mem => (List.mem_append.mp mem).elim (a _) (b _)

theorem orientedDebit_append {D F : DirectedSystem w} (a : noLoops D) (b : noLoops F) :
    orientedDebit (D++F) (noLoops_append a b)=orientedDebit D a++orientedDebit F b := by
  simp only [orientedDebit,List.attach_append,List.map_append,List.map_map,Function.comp_def]

/-- One ledger carries the dated true guard arcs, the span of each
physically debited system, and the earlier core payments. The two
palettes are separated by their literal edge membership. -/
structure ClosedLedger (Q : List (Fin w)) (pending : List (Fin w×Fin w)) (q r : Nat) where
  core : List (Edge w)
  coreND : core.Nodup
  safe : ∀ e∈core,e∉(cliqueZone Q).edges
  star : DirectedSystem w
  noLoops : noLoops star
  state : GuardRun pending star q r
  physical : AssistedPayments (cliqueZone Q) Q r q
  exactPaid : physical.paid=orientedDebit star noLoops

namespace ClosedLedger
variable {Q : List (Fin w)} {q r : Nat} {pending : List (Fin w×Fin w)}

def start (Q : List (Fin w)) (pending : List (Fin w×Fin w)) (q : Nat)
    (early : List (Edge w)) (nd : early.Nodup) (safe : ∀ e∈early,e∉(cliqueZone Q).edges) :
    ClosedLedger Q pending q 0 where
  core := early
  coreND := nd
  safe := safe
  star := []
  noLoops := by simp [Assisted.noLoops]
  state := guard_mass_empty pending q
  physical := AssistedPayments.start _ _ _
  exactPaid := rfl

/-- Consume the current guest's genuine core debit and spanning system
in the very same state. This pays each host edge at most once and
exposes the next residual to the ordinary row constructor. -/
def advance (L : ClosedLedger Q pending q r) (rest : List (Fin w×Fin w))
    (core : List (Edge w)) (coreND : core.Nodup)
    (coreFresh : core⊆(debitForest (Edge.graphComplete w) L.core).edges)
    (coreSafe : ∀ e∈core,e∉(cliqueZone Q).edges)
    (F : DirectedSystem w) (nl : Assisted.noLoops F) (state : GuardRun rest (L.star++F) q (r+1))
    (nd : (orientedDebit F nl).Nodup)
    (live : orientedDebit F nl⊆(debitForest (cliqueZone Q) (orientedDebit L.star L.noLoops)).edges)
    (len : (orientedDebit F nl).length≤q)
    (cover : ∀ x∈Q,∃ e∈orientedDebit F nl,endpoint e x) :
    ClosedLedger Q rest q (r+1) where
  core := L.core++core
  coreND := List.nodup_append.mpr ⟨L.coreND,coreND,fun e he _f hf eq =>
    (mem_debitForest.mp (coreFresh hf)).2 (eq ▸ he)⟩
  safe := fun _ h => (List.mem_append.mp h).elim (L.safe _) (coreSafe _)
  star := L.star++F
  noLoops := noLoops_append L.noLoops nl
  state := state
  physical := L.physical.push _ nd (by change _⊆(debitForest (cliqueZone Q) L.physical.paid).edges; rw [L.exactPaid]; exact live) len cover
  exactPaid := by
    rw [AssistedPayments.push_paid,L.exactPaid,orientedDebit_append L.noLoops nl]

theorem whole_paid_nodup (L : ClosedLedger Q pending q r) :
    (L.core++L.physical.paid).Nodup :=
  List.nodup_append.mpr ⟨L.coreND,L.physical.disjoint,fun e he _f hf eq =>
    L.safe e he (eq.symm ▸ L.physical.physical hf)⟩

theorem rows_exact (L : ClosedLedger Q pending q r) (s : Nat) (s0 : 0<s)
    (len : Q.length=s+r) (nd : Q.Nodup) : ∀ x,L.physical.residual.degree x<s := by
  have bill := debit_degree _ L.physical.paid L.physical.disjoint L.physical.physical
  intro x
  have e := bill x
  change L.physical.residual.degree x+(L.physical.paid.filter (Graph.incident x)).length=
    (cliqueZone Q).degree x at e
  by_cases m : x∈Q
  · have d := cliqueZone_degree Q nd m
    have z := L.physical.degree_credit m
    omega
  · have d := cliqueZone_off Q m
    omega

end ClosedLedger
end BHPT.SmallCore.Assisted
