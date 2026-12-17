module
public import BHPT.PathChestPatch

@[expose] public section

/-! Universal absorption of *all* simple balanced directed subgraphs
on a prescribed core, not merely one chosen balanced subgraph.
No divisibility other than directed balance is required. Connector
growth is quartic in the total number of core sites. -/
namespace BHPT.PathCase.Engine

variable {b D : Nat} {E A H : ArcStock b}
  {core : List (Site b)} {ban : List (Fin b)}

def onCore (core : List (Site b)) (H : ArcStock b) :=
  ∀ e ∈ H, e.1 ∈ core ∧ e.2 ∈ core

def wireBill (k : Nat) := 8*k+33*(k+k*k)
def reserveCost (m : Nat) := wireBill (m*m)

structure Absorbs (A : ArcStock b) (core : List (Site b)) : Prop where
  clear : ∀ H, onCore core H → H.Nodup → Valid H → Balanced H → Tiled (A++H)

theorem Absorbs.park (q : Absorbs A core) : Tiled A := by
  simpa using q.clear [] (by simp [onCore]) List.nodup_nil
    (by simp [Valid]) Tiled.empty.balanced

theorem Absorbs.finish (q : Absorbs A core)
    (part : (A++H).Perm E) (v : Valid E) (e : E.Nodup)
    (be : Balanced E) (inside : onCore core H) : Tiled E := by
  have bn := Balanced.remaining (Balanced.perm be part.symm) q.park.balanced
  have sn := (List.nodup_append.mp (part.symm.nodup e)).2.1
  have vh : Valid H := fun k hk => v _ (part.mem_iff.mp (List.mem_append.mpr (.inr hk)))
  exact (q.clear H inside sn vh bn).perm part

theorem assemble {h : Site b} {I O : Leads b} {B : ArcStock b}
    (nd : core.Nodup)
    (a : Universal B (offers (grid core core)) (circuitFor h I O)) :
    Absorbs ((grid core core).flatMap (both h I O) ++ B) core := by
  constructor
  intro H ins hn v q
  have u := grid_simple nd nd
  obtain ⟨L,p⟩ := patch (grid_balanced core nd) u v q hn
    (fun e he => grid_mem.mpr (ins e he))
  have join := (a.activate L (p.simple u) p.listed).perm (p.pay h I O)
  apply join.active.perm
  rw [List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

theorem universal_reserve (ok : Valid E) (rich : Reach E D)
    (core : List (Site b)) (nd : core.Nodup)
    (ban : List (Fin b)) (inside : ∀ z ∈ core, z.2 ∈ ban)
    (room : ban.length + 1 + 2*reserveCost core.length ≤ D) :
    ∃ A, Planted E ban (reserveCost core.length) A ∧ Absorbs A core := by
  obtain ⟨z,hz,_⟩ := choose_site rich .x [] (by simp [Admissible]) ban (by omega)
  let h : Site b := (.x,z)
  let U := grid core core
  let B := z :: ban
  have u : Tickets h B U := by
    intro e he
    have m := grid_mem.mp he
    have x := inside _ m.1
    have y := inside _ m.2
    exact ⟨List.mem_cons_of_mem _ x,List.mem_cons_of_mem _ y,
      fun f => hz (by change h.2 ∈ ban;rw [f];exact x),
      fun f => hz (by change h.2 ∈ ban;rw [f];exact y)⟩
  have fit : B.length + 2*wireBill U.length ≤ D := by
    unfold B U;rw [List.length_cons,grid_size];exact room
  unfold wireBill at fit
  have old : h.2 ∈ B := List.mem_cons_self ..
  obtain ⟨I,O,w⟩ := wire_tickets ok rich (h:=h) rfl U (grid_simple nd nd)
    B old u (by omega)
  have pw := w.placed
  have cost := pw.cost
  have menu := offers_count U
  obtain ⟨R,pr,ur⟩ := plant_menu ok rich (offers U) (circuitFor h I O)
    (offers_legal ok rfl old u w)
    (B ++ labels (U.flatMap (both h I O))) (by rw [List.length_append,label_count];omega)
  refine ⟨_,(pw.append pr).weak (fun _ m => List.mem_cons_of_mem _ m) ?_,assemble nd ur⟩
  have size : reserveCost core.length = wireBill U.length := by
    unfold U;rw [grid_size];rfl
  rw [size,wireBill];omega

end BHPT.PathCase.Engine
