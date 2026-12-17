module
public import BHPT.PathCaseFCorrRun

@[expose] public section

/-! The finite end-to-end Stage-F theorem: use actual E menus,
exact E stock and the stated initial scalar inequalities, route
every original J1 request, and produce the exact chest stock
with the unchanged J0 requests and guest masks. -/

namespace BHPT.PathCase.FProgram
variable {n g t j : Nat} {L : SideLayout n} {G : Graph (hostOrder n)}
variable (J : FProgram (hostOrder n) g t)

structure FReceipt (G : Graph (hostOrder n)) (L : SideLayout n)
    (A : List (Fin j×Fin n)) (mask : Fin j→List (Fin (hostOrder n))) where
  complete : J.Prefix G
  empty : complete.left=[]
  allOriginal : (complete.paid.map Entry.id).Perm (List.finRange t)
  terminal : FStock L j
  actual : terminal.residual=complete.current
  pending : terminal.pending=A
  kept : terminal.forbidden=mask

/-- Exact physical completion at the supplied Stage E data. This
theorem has no assumed step-validity, perturbation or placement
certificate. The inequalities in CorrectionStock are all on
the initial true menus and counts. -/
theorem finish_actual (L : SideLayout n) (G : Graph (hostOrder n))
    (A : List (Fin j×Fin n)) (mask : Fin j→List (Fin (hostOrder n)))
    (side : Fin (hostOrder n)→Bool) (sl : ∀ x,side (L.left.toFun x)=false)
    (sr : ∀ x,side (L.right.toFun x)=true)
    (C reserve freeCap forcedCap rounds : Nat)
    (stock : J.CorrectionStock G side (L.pendingPairs A) C reserve freeCap forcedCap rounds)
    (active : ∀ e∈G.edges,e.low≠L.special ∧ e.high≠L.special)
    (noMate : ∀ x,L.arc (x,x)∉G.edges)
    (undup : A.Nodup) (edgeStock : G.edges.length=3*A.length+11*t) :
    Nonempty (J.FReceipt G L A mask) := by
  let S := CorrectionState.start stock
  obtain ⟨T,_,zero⟩ := S.finish stock
  obtain ⟨Q,done,_,stable⟩ := T.ledger.ordinary_finish side (L.pendingPairs A) C reserve stock.menus
  have q := Q.requestStock
  rw [done,List.nil_append] at q
  have plen := q.length_eq
  rw [List.length_map,List.length_finRange] at plen
  let U := Q.paid.map (Entry.route J)
  have rlen : ∀ R∈U,R.length=11 := by
    intro R hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have ulen : U.length=t := by simpa only [U,List.length_map] using plen
  have budget := SideLayout.final_exact_budget U rlen A.length t ulen edgeStock Q.physical
  have fzero (x : Fin (hostOrder n)) :
      FDiscrepancy side Q.current (L.pendingPairs A) [] x=0 := by
    have d := (stable x).trans (zero x)
    simpa [Prefix.discrepancy,Prefix.remainderJobs,done] using d
  let F := L.finalStock side Q.current A (fun e m => active e (Q.current_sub m))
    (fun x m => noMate x (Q.current_sub m)) sl sr undup mask budget fzero
  exact ⟨⟨Q,done,q,F,rfl,rfl,rfl⟩⟩

end BHPT.PathCase.FProgram
