module
public import BHPT.SmallCoreAssistedPanelOwnership

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

/-- No unresolved high-degree site can hide in a tiny positive
unpeeled roster: the exact original source stock forces a large
combined passive/exceptional panel. -/
theorem PeelRun.large_if_nonempty {F : Fin w→Tree} {P E Z : List (Fin w)} {D : List (Edge w)}
    (R : PeelRun F P E Z D) (x : Fin w) (hx : x∈Z) (n b : Nat)
    (size : 2≤(F x).size) (half : n≤2*(F x).size) (core : (F x).coreLabels.length≤b)
    (edges : (F x).coreGraph.edges.length≤b) (b0 : 0<b) (tiny : 600000000000000000*b≤n) :
    2000000≤(P++Z).length := by
  let T := F x
  let q := (P++Z).length
  have h (u : Fin T.order) : tipCount T u<q := by
    have a := R.closed x hx u
    simpa only [q,List.length_append,Nat.add_comm] using a
  obtain ⟨L,Lnd,sub,_,_,_,bill⟩ :=
    eligible_independent T ⟨0,T.nonempty⟩ n b 1 q size half b0 core edges
      (by omega) (by omega) (fun u _ => h u) (fun _ => true)
  have g : mass L (tipCount T)≤q*L.length := by
    have a := DegreeLedger.sum_map_le L (tipCount T) (fun _ => q)
      (fun u _ => Nat.le_of_lt (h u))
    change mass L (tipCount T)≤mass L (fun _ => q) at a
    simpa only [mass_const] using a
  have count := Nat.le_trans (Lnd.length_le_of_subset sub) core
  have p := Nat.le_trans g (Nat.mul_le_mul_left q count)
  have h1 := Nat.le_trans tiny (Nat.le_trans bill (Nat.mul_le_mul_left 10 p))
  have eq : 10*(q*b)=b*(10*q) := by ac_rfl
  rw [eq,Nat.mul_comm 600000000000000000 b] at h1
  have k := Nat.le_of_mul_le_mul_left h1 b0
  change 2000000≤q
  omega

/-- Exact zero-assisted case. No lower bound on p other than
positivity is needed, and the host rows cover the original residual. -/
theorem PeelRun.no_help {F : Fin w→Tree} {P E : List (Fin w)} {D : List (Edge w)}
    (R : PeelRun F P E [] D) (nd : (E++P).Nodup) (p0 : 0<P.length) :
    ∃ B : PassiveRows (cliqueZone P) P.length,
      D.Nodup ∧ ∀ e,e∈(debitForest (cliqueZone (E++P)) D).edges ↔
        e∈((List.finRange P.length).flatMap B.rows) := by
  have np := (List.nodup_append.mp nd).2.1
  let A' : AssistedPayments (cliqueZone (P++[])) (P++[]) ([] : List (Fin w)).length (P++[]).length :=
    AssistedPayments.start (cliqueZone (P++[])) (P++[]) (P++[]).length
  obtain ⟨rows⟩ := small_assisted_rows P [] (by simpa using np) p0 (by simp) A'
  have g : A'.residual=cliqueZone P := by
    change debitForest (cliqueZone (P++[])) []=cliqueZone P
    rw [List.append_nil]
    unfold debitForest
    congr 1
    change ((cliqueZone P).edges.filter (fun _ => true))=(cliqueZone P).edges
    exact List.filter_eq_self.mpr (by simp)
  let B : PassiveRows (cliqueZone P) P.length := g ▸ rows
  refine ⟨B,R.debit_distinct nd,fun e => ?_⟩
  exact (R.residual_edges nd e).trans B.exact.mem_iff.symm

end BHPT.SmallCore.Assisted
