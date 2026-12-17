module
public import BHPT.PathChestPotential

@[expose] public section

/-! A finite sufficient condition for colouring a physical decomposition.
The projected candidate counts here are for the original, untrimmed
network, not for a random set of surviving columns. -/
namespace BHPT.PathCase
open SmallCore

variable {b j : Nat} {C : Chest b j} {L : List (Triangle b)}
    {D E : List (Diamond b j)} {z : Fin b}

def Chest.offers (C : Chest b j) (L : List (Triangle b)) (z : Fin b) :
    List (Diamond b j) :=
  (fibre L z).flatMap fun t =>
    ((C.jobs z).filter fun a => decide (C.openSlot [] t a)).map fun a => t.atRow a.1

theorem Chest.Step.contains (s : C.Step L z D E) :
    E ⊆ C.offers L z := by
  intro x hx
  have hm := s.physical.subset (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hc := s.requests.subset (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hf := s.fresh x hx
  have h : C.openSlot [] x.physical x.req :=
    ⟨hf.1,hf.2.1,hf.2.2.1,by simp,by simp⟩
  exact List.mem_flatMap.mpr ⟨x.physical,hm,List.mem_map.mpr
    ⟨x.req,List.mem_filter.mpr ⟨hc,decide_eq_true h⟩,rfl⟩⟩

/-- A row-side alarm fixes one physical coordinate.  A column-side
alarm fixes one guest. The predicate may narrow either of these;
a single step contributes at most one, for any choices of the masks. -/
inductive Probe (b j : Nat) where
  | left (x : Fin b) (mask : Fin j → Bool)
  | right (y : Fin b) (mask : Fin j → Bool)
  | guest (s : Fin j) (mask : Triangle b → Bool)

def Probe.hit : Probe b j → Diamond b j → Bool
  | .left x m, a => (a.x == x) && m a.s
  | .right y m, a => (a.y == y) && m a.s
  | .guest s m, a => (a.s == s) && m a.physical

theorem count_le_one_on {α β : Type} [DecidableEq β] (M : List α)
    (f : α → β) (nd : (M.map f).Nodup) (a : β)
    (test : α → Bool) (hit : ∀ x ∈ M, test x = true → f x = a) :
    M.countP test ≤ 1 := by
  have hn : M.Nodup := nodup_of_key nd
  have n : ((M.filter test).map f).Nodup :=
    nodup_key (hn.filter _) fun x hx y hy e =>
      key_injective nd (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 e
  have hs : (M.filter test).map f ⊆ [a] := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_singleton.mpr (hit x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2)
  simpa [List.countP_eq_length_filter] using n.length_le_of_subset hs

theorem Chest.Step.single (p : C.Physical L) (s : C.Step L z D E)
    (t : Probe b j) : E.countP t.hit ≤ 1 := by
  cases t with
  | left x m =>
    have n := (s.physical.map Triangle.x).symm.nodup (p.fibre_left z)
    rw [List.map_map] at n
    apply count_le_one_on E Diamond.x n x
    intro u _
    simp [Probe.hit]
    exact fun h _ => h
  | right y m =>
    have n := (s.physical.map Triangle.y).symm.nodup (p.fibre_right z)
    rw [List.map_map] at n
    apply count_le_one_on E Diamond.y n y
    intro u _
    simp [Probe.hit]
    exact fun h _ => h
  | guest a m =>
    have hn := s.requests.symm.nodup (C.pending_nodup.filter _)
    apply count_le_one_on E Diamond.req hn (a,z)
    intro u hu hh
    have hub : u.s = a := by
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
    have hz := (Chest.mem_jobs.mp (s.requests.subset (List.mem_map.mpr ⟨u,hu,rfl⟩))).2
    exact Prod.ext hub hz

def Chest.fee (C : Chest b j) (L : List (Triangle b)) (t : Probe b j)
    (z : Fin b) : Nat := (C.offers L z).countP t.hit

theorem Chest.Menu.cost {d : Nat} (M : C.Menu L z D d) (t : Probe b j) :
    M.outcomes.flatten.countP t.hit ≤ C.fee L t z := by
  have sub : M.outcomes.flatten ⊆ C.offers L z := by
    intro x hx
    obtain ⟨E,he,hx'⟩ := List.mem_flatten.mp hx
    exact (M.steps E he).contains hx'
  have subf : M.outcomes.flatten.filter t.hit ⊆ (C.offers L z).filter t.hit := by
    intro x hx
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub ha,hb⟩
  unfold fee
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact List.Nodup.length_le_of_subset (M.spread.filter _) subf

/-- Genuine robustness here is a cut assertion on each remaining
graph after any prefix passing the individual loss caps. No choice of
matching, conditional expectation or successful terminal history occurs
as a hypothesis. -/
theorem Chest.solve_of_budget (p : C.Physical L)
    (tests : List (Probe b j)) (d cap : Nat)
    (budget : Monitor.Safe Probe.hit d (C.fee L) tests cap (List.finRange b) [])
    (cuts : ∀ z zs D, C.Progress L (z::zs) D → (z::zs).Nodup →
      (∀ t ∈ tests, D.countP t.hit < cap) →
      ∃ n k, ∃ A : C.Net L z D n k, A.Cuts d) : C.Solved := by
  apply Chest.solve_of_progress p (Monitor.Safe Probe.hit d (C.fee L) tests cap) budget
  intro z zs D pr nd good
  obtain ⟨n,k,A,hA⟩ := cuts z zs D pr nd (fun _ ht => good.below ht)
  obtain ⟨M⟩ := A.menu hA
  obtain ⟨E,he,keep⟩ := Monitor.choose good M.outcomes M.size
    (fun t _ E he => (M.steps E he).single p t) (fun t _ => M.cost t)
  exact ⟨E,M.steps E he,keep⟩

end BHPT.PathCase
