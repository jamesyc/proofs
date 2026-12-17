module
public import BHPT.PathChestLeads

@[expose] public section

/-! Simultaneous planting of every lead, before the unknown
balanced core has been selected. -/
namespace BHPT.PathCase.Engine
variable {b D : Nat} {E : ArcStock b} {h : Site b}

theorem wire_tickets (ok : Valid E) (rich : Reach E D) (root : h.1 = .x)
    (U : ArcStock b) (nd : U.Nodup) (ban : List (Fin b))
    (old : h.2 ∈ ban) (u : Tickets h ban U)
    (room : ban.length + 16*U.length ≤ D) :
    ∃ I O, Wiring E h ban U I O := by
  induction U generalizing ban with
  | nil =>
    exact ⟨fun _ => [],fun _ => [],Planted.empty _ _ _,by simp,by simp,by simp⟩
  | cons e U ih =>
    rw [List.length_cons] at room
    have neu := List.nodup_cons.mp nd
    obtain ⟨L,M,p,q,sep,w⟩ := plan_head ok rich root old
      (u e (List.mem_cons_self ..)) (by omega)
    let B := ban ++ labels (span h e.1 L ++ span e.2 h M)
    have sub : ban ⊆ B := List.subset_append_left ..
    have iL : labels (span h e.1 L) ⊆ B := by
      unfold B labels
      rw [List.flatMap_append]
      exact List.Subset.trans (List.subset_append_left ..) (List.subset_append_right ..)
    have iM : labels (span e.2 h M) ⊆ B := by
      unfold B labels
      rw [List.flatMap_append]
      exact List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)
    have u' : Tickets h B U := by
      intro f hf
      have t := u f (List.mem_cons_of_mem _ hf)
      exact ⟨sub t.1,sub t.2.1,t.2.2⟩
    have m : B.length + 16*U.length ≤ D := by
      unfold B; rw [List.length_append,label_count];have t := w.cost;omega
    obtain ⟨I,O,g⟩ := ih neu.2 B (sub old) u' m
    let I' : Leads b := fun a => if a = e then L else I a
    let O' : Leads b := fun a => if a = e then M else O a
    have hi : I' e = L := by unfold I';exact ite_eq_left rfl
    have ho : O' e = M := by unfold O';exact ite_eq_left rfl
    have ti (a) (ha : a ∈ U) : I' a = I a :=
      ite_eq_right (c := a = e) (fun eq => neu.1 (eq ▸ ha))
    have toL (a) (ha : a ∈ U) : O' a = O a :=
      ite_eq_right (c := a = e) (fun eq => neu.1 (eq ▸ ha))
    refine ⟨I',O',?_,?_,?_,?_⟩
    · have t : U.flatMap (both h I' O') = U.flatMap (both h I O) := by
        apply flat_on;intro a ha;unfold both leadIn leadOut; rw [ti a ha,toL a ha]
      have u0 : both h I' O' e = span h e.1 L ++ span e.2 h M := by
        unfold both leadIn leadOut;rw [hi,ho]
      rw [List.flatMap_cons,t,u0]
      exact (w.append g.placed).weak (fun _ h => h) (by rw [List.length_cons];omega)
    · intro a ha
      rcases List.mem_cons.mp ha with eq|m
      · rw [eq,hi];exact p
      · rw [ti a m];exact (g.incoming a m).weak sub
    · intro a ha
      rcases List.mem_cons.mp ha with eq|m
      · rw [eq,ho];exact q
      · rw [toL a m];exact (g.outgoing a m).weak sub
    · intro a ha c hc
      rcases List.mem_cons.mp ha with ea|ma <;> rcases List.mem_cons.mp hc with ec|mc
      · rw [ea,ec,hi,ho];exact sep
      · rw [ea,hi,toL c mc];exact (avoid_lead (g.outgoing c mc) iL).flip
      · rw [ec,ho,ti a ma];exact avoid_lead (g.incoming a ma) iM
      · rw [ti a ma,toL c mc];exact g.apart a ma c mc

end BHPT.PathCase.Engine
