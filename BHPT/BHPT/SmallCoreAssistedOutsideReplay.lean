module
public import BHPT.SmallCoreAssistedLargeStep
public import BHPT.SmallCoreAssistedReplay

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Dated §3.2 systems on the large cut, including the original
outside label used at each step. Slot coverage and freshness use the
very same oriented arcs as the guard recurrence. -/
structure OutsideReplay (Q C : List (Fin w)) (q : Nat)
    (pending : List (Fin w×Fin w)) (done : List (Fin w)) where
  arcs : DirectedSystem w
  loop : noLoops arcs
  guard : GuardRun pending arcs q done.length
  physical : AssistedPayments (cutZone Q C) Q done.length q
  exact : physical.paid=orientedDebit arcs loop
  tails : ∀ a∈arcs,a.1∈Q++done
  charged : ∀ x∈done,∃ edge∈physical.paid,endpoint edge x

namespace OutsideReplay
variable {Q C : List (Fin w)} {q : Nat} {pending : List (Fin w×Fin w)}
  {done : List (Fin w)} (L : OutsideReplay Q C q pending done)

def start (Q C : List (Fin w)) (q : Nat) (pending : List (Fin w×Fin w)) :
    OutsideReplay Q C q pending [] :=
  ⟨[],by simp [noLoops],guard_mass_empty pending q,AssistedPayments.start _ _ _,rfl,
    by simp,by simp⟩

theorem out_fresh (x : Fin w) (notQ : x∉Q) (notDone : x∉done) :
    neverCenter L.arcs x := by
  intro a am eq
  exact (List.mem_append.mp (eq ▸ L.tails a am)).elim notQ notDone

def push (x : Fin w) (rest : List (Fin w×Fin w))
    (F : DirectedSystem w) (nf : noLoops F)
    (state : GuardRun rest (L.arcs++F) q (done.length+1))
    (nd : (orientedDebit F nf).Nodup)
    (live : orientedDebit F nf⊆(debitForest (cutZone Q C) (orientedDebit L.arcs L.loop)).edges)
    (scope : orientedDebit F nf⊆(cliqueZone (Q++[x])).edges)
    (size : (orientedDebit F nf).length≤q)
    (hit : ∀ y∈Q,∃ e∈orientedDebit F nf,endpoint e y)
    (out : ∃ e∈orientedDebit F nf,endpoint e x) :
    OutsideReplay Q C q rest (done++[x]) := by
  let use := L.physical.push (orientedDebit F nf) nd (by
    change _⊆(debitForest (cutZone Q C) L.physical.paid).edges
    rw [L.exact]
    exact live) size hit
  have bill : use.paid=L.physical.paid++orientedDebit F nf :=
    AssistedPayments.push_paid _ _ _ _ _ _
  have ld : done.length+1=(done++[x]).length := by simp
  let recast {i j : Nat} (h : i=j) (B : AssistedPayments (cutZone Q C) Q i q) :
      AssistedPayments (cutZone Q C) Q j q := h ▸ B
  have eq {i j : Nat} (h : i=j) (B : AssistedPayments (cutZone Q C) Q i q) :
      (recast h B).paid=B.paid := by cases h; rfl
  refine ⟨L.arcs++F,noLoops_append L.loop nf,ld ▸ state,recast ld use,?_,?_,?_⟩
  · rw [eq,bill,L.exact,orientedDebit_append L.loop nf]
  · intro a am
    rcases (List.mem_append.mp am) with old|new
    · simpa only [List.append_assoc] using List.mem_append_left [x] (L.tails a old)
    · have on := clique_iff_onPanel.mp (scope (paid_arc nf new))
      have l := on.1
      have h := on.2
      have src : a.1∈Q++[x] := by
        dsimp [Edge.ofDistinct,Edge.low,Edge.high] at l h
        split at l <;> split at h <;> grind
      simpa only [List.append_assoc] using
        (List.mem_append.mp src).elim
          (fun h => List.mem_append_left (done++[x]) h)
          (fun h => List.mem_append_right Q (List.mem_append_right done h))
  · intro y ym
    rw [eq,bill]
    rcases List.mem_append.mp ym with old|new
    · obtain ⟨e,em,hit⟩ := L.charged y old
      exact ⟨e,List.mem_append_left _ em,hit⟩
    · have h : y=x := List.mem_singleton.mp new
      obtain ⟨e,em,hit⟩ := out
      exact ⟨e,List.mem_append_right _ em,h ▸ hit⟩

/-- Finishing all actual outside labels provides native input to the
same degree check and equitable coloring used for the ordinary rows. -/
theorem row_stock_closed (closed : done=C) (nd : (Q++C).Nodup) (q0 : 0<Q.length) :
    ∀ y,L.physical.residual.degree y<Q.length := by
  subst done
  exact large_residual_degree Q C nd q0 L.physical L.charged

end OutsideReplay
end BHPT.SmallCore.Assisted
