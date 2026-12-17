module
public import BHPT.SmallCoreAssistedSmallInstance

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

/-- Small-remainder specialization starting with an actual earlier
peel. Original guests, guarded placements, true residual edges, and
balanced ordinary rows all belong to one physical panel. W-only
inherited stock is excluded separately, so unrelated early peel
edges do not falsely consume the donor-contact budget. -/
theorem closed_small_panel {F : Fin w→Tree} {P E Z W : List (Fin w)} {D early : List (Edge w)}
    (peel : PeelRun F P E Z D) (n b K : Nat)
    (Epn : (E++P).Nodup) (Wnd : W.Nodup)
    (separate : ∀ x∈W,x∉E++P)
    (passive : 0<P.length) (small : 8*Z.length≤P.length)
    (big : 2000000≤(P++Z).length) (fit : (P++Z).length≤W.length)
    (size : ∀ x∈Z,2≤(F x).size ∧ n≤2*(F x).size)
    (bPos : 0<b) (core : ∀ x∈Z,(F x).coreLabels.length≤b ∧ (F x).coreGraph.edges.length≤b)
    (enough : 20000020*(P++Z).length≤n)
    (K0 : 3000000000000≤K) (tiny : 600000000000000000*b≤n)
    (Ktiny : 100*(K*b)≤n) (tinyW : b≤W.length/1000)
    (earlyND : early.Nodup) (earlyW : ∀ e∈early,onPanel W e)
    (earlyCount : early.length≤W.length*(W.length/1000))
    (earlyDegree : ∀ x∈W,(targetsInto early W x).length≤W.length/10+b) :
    ∃ L : List (ClosedGuest F (P++Z).length K n b),L.map ClosedGuest.id=Z ∧
      ∃ M : IterationParameters (P++Z) W (P++Z).length n b Z.length,
      ∃ first : IterationStock M L 0,first.ledger.core=early ∧
      ∃ stop : IterationStock M ([] : List (ClosedGuest F (P++Z).length K n b)) Z.length,
      Nonempty (ClosedTransfers M first stop) ∧
      Nonempty (PassiveRows stop.ledger.physical.residual P.length) ∧
      (D++(stop.ledger.core++stop.ledger.physical.paid)).Nodup ∧
      ∀ e,e∈(debitForest (cliqueZone (E++P)) (D++(stop.ledger.core++stop.ledger.physical.paid))).edges
        ↔ e∈stop.ledger.physical.residual.edges := by
  let Q := P++Z
  let q := Q.length
  have sub : Q⊆E++P := by
    intro x xm
    rcases List.mem_append.mp xm with h|h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (peel.remain h)
  have Qnd : Q.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp Epn).2.1,?_ ,?_⟩
    · have en := (List.nodup_append.mp Epn).1
      -- The native removal roster is a sublist of the initial original roster.
      have h : ∀ {C R paid},PeelRun F P C R paid→List.Sublist R C := by
        intro C R paid run
        induction run with
        | stop => exact List.Sublist.refl _
        | remove _ _ _ _ _ ih => exact ih.trans List.erase_sublist
      exact en.sublist (h peel)
    · intro x px y zy e
      exact (List.nodup_append.mp Epn).2.2 y (peel.remain zy) x px e.symm
  have pal (x : Fin w) (w : x∈W) : x∉Q := fun h => separate x w (sub h)
  have s9 : 9*Z.length≤q := by simp only [q,Q,List.length_append]; omega
  have nPos : 0<n := by change 2000000≤q at big; change 20000020*q≤n at enough; omega
  obtain ⟨L,ids,gd,gi⟩ := compile_small_roster peel n b K Qnd small size bPos core
    (by omega) Ktiny enough (by omega) (by omega)
  have count : L.length=Z.length := by have z := congrArg List.length ids; simpa only [List.length_map] using z
  let M := small_parameters Q W n b Z.length early.length Qnd Wnd pal s9 big fit nPos tiny tinyW earlyCount
  have est := init_early_from_W pal earlyW
  let first := IterationStock.start M L count early earlyND est.1 gd
    (Nat.le_refl _) (Nat.le_of_eq est.2.1)
    (fun x hx => by change _≤0; rw [est.2.2.1 x hx]; exact Nat.le_refl _)
    earlyDegree (fun x hx => by rw [est.2.2.2 x hx]; simp)
  obtain ⟨last,⟨trace⟩⟩ := run_closed_ledger M K0 L first gd gi (fun g gm => core _ (ids ▸ List.mem_map.mpr ⟨g,gm,rfl⟩))
  have cs := trace.core_support (fun e em =>
    ⟨List.mem_append_right _ (earlyW e em).1,List.mem_append_right _ (earlyW e em).2⟩) gi
  obtain ⟨unique,exactResidual⟩ := peel.join_physical last.ledger Epn separate cs
  exact ⟨L,ids,M,first,rfl,last,⟨trace⟩,closed_ordinary_rows last passive small,unique,exactResidual⟩

end BHPT.SmallCore.Assisted
