module
public import BHPT.PathChestLoops

@[expose] public section

/-! Balanced residuals are exactly what is needed to park the
unused leads. A choice consumes one incoming and one outgoing
lead. Its only other use of an old edge is the requested single
arc of an activated ticket. -/
namespace BHPT.PathCase.Engine
abbrev Pick (b : Nat) :=
  Dart (Site b) ⊕ (Dart (Site b) × Dart (Site b))

variable {b : Nat} {E U : ArcStock b} {h : Site b} {ban : List (Fin b)}
  {I O : Leads b}

def firstTicket : Pick b → Dart (Site b)
  | .inl e => e
  | .inr p => p.1

def lastTicket : Pick b → Dart (Site b)
  | .inl e => e
  | .inr p => p.2

def requested : Pick b → ArcStock b
  | .inl e => [e]
  | .inr _ => []

def circuitFor (h : Site b) (I O : Leads b) (u : Pick b) :=
  leadIn h I (firstTicket u) ++ (requested u ++ leadOut h O (lastTicket u))

def canActivate (e : Dart (Site b)) :=
  decide (e.1.1.next = e.2.1 ∧ e.1.2 ≠ e.2.2)

def offers (U : ArcStock b) : List (Pick b) :=
  (U.filter canActivate).map Sum.inl ++
    ((grid U U).filter (fun p => decide (p.1.1 = p.2.2))).map Sum.inr

theorem offers_count (U : ArcStock b) :
    (offers U).length ≤ U.length + U.length * U.length := by
  rw [offers,List.length_append,List.length_map,List.length_map,← grid_size U U]
  exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)

theorem offers_legal (ok : Valid E) (root : h.1 = .x)
    (old : h.2 ∈ ban) (ticket : Tickets h ban U) (wire : Wiring E h ban U I O) :
    ∀ u ∈ offers U, Rim (circuitFor h I O u) := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have m := List.mem_filter.mp he
    exact through_edge ok root old ticket wire m.1 (by unfold ordered;exact of_decide_eq_true m.2)
  · obtain ⟨⟨e,f⟩,hm,rfl⟩ := List.mem_map.mp h
    have m := List.mem_filter.mp hm
    have d := grid_mem.mp m.1
    exact through_point ok root old ticket wire d.1 d.2 (of_decide_eq_true m.2)

structure Patch (U H : ArcStock b) (L : List (Pick b)) : Prop where
  listed : L ⊆ offers U
  left : (L.map firstTicket).Perm U
  right : (L.map lastTicket).Perm U
  extra : L.flatMap requested = H

theorem Patch.simple {H : ArcStock b} {L : List (Pick b)} (p : Patch U H L)
    (nd : U.Nodup) : L.Nodup := nodup_of_key (p.left.symm.nodup nd)

theorem Patch.pay {H : ArcStock b} {L : List (Pick b)} (p : Patch U H L)
    (h : Site b) (I O : Leads b) :
    (L.flatMap (circuitFor h I O)).Perm (U.flatMap (both h I O) ++ H) := by
  have fi := p.left.flatMap_right (leadIn h I)
  have lo := p.right.flatMap_right (leadOut h O)
  rw [List.flatMap_map] at fi lo
  have tail := flat_pair L requested (fun x => leadOut h O (lastTicket x))
  rw [p.extra] at tail
  have tail' := tail.trans ((lo.append_left _).trans List.perm_append_comm)
  have head := flat_pair L (fun x => leadIn h I (firstTicket x))
    (fun x => requested x ++ leadOut h O (lastTicket x))
  have all := head.trans (fi.append tail')
  have stack := (flat_pair U (leadIn h I) (leadOut h O)).symm.append_right H
  rw [List.append_assoc] at stack
  exact all.trans stack

theorem direct_pay (H : ArcStock b) :
    ((H.map Sum.inl : List (Pick b)).flatMap requested) = H := by
  induction H with
  | nil => rfl
  | cons e H ih => rw [List.map_cons,List.flatMap_cons,ih];rfl

theorem idle_pay (P : List (Dart (Site b) × Dart (Site b))) :
    ((P.map Sum.inr : List (Pick b)).flatMap requested) = [] := by
  induction P with
  | nil => rfl
  | cons e P ih => rw [List.map_cons,List.flatMap_cons,ih];rfl

theorem patch {H : ArcStock b} (base : Balanced U) (nd : U.Nodup)
    (live : Valid H) (balance : Balanced H) (hn : H.Nodup) (sub : H ⊆ U) :
    ∃ L, Patch U H L := by
  let V := Binary.complement U H
  have partition : (H++V).Perm U := Binary.complement_partition nd hn sub
  have res : Balanced V := Balanced.remaining (Balanced.perm base partition.symm) balance
  obtain ⟨P,l,r,a⟩ := align Prod.fst Prod.snd res
  let L : List (Pick b) := H.map Sum.inl ++ P.map Sum.inr
  refine ⟨L,?_,?_,?_,?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,List.mem_filter.mpr
        ⟨sub he,decide_eq_true (live e he)⟩,rfl⟩))
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      have s : V ⊆ U := fun _ m => (List.mem_filter.mp m).1
      have e : p.1 ∈ U := s (l.mem_iff.mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
      have f : p.2 ∈ U := s (r.mem_iff.mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨grid_mem.mpr ⟨e,f⟩,decide_eq_true (a p hp)⟩,rfl⟩))
  · unfold L; rw [List.map_append,List.map_map,List.map_map]
    change (H.map id ++ P.map Prod.fst).Perm U
    rw [List.map_id];exact (l.append_left H).trans partition
  · unfold L; rw [List.map_append,List.map_map,List.map_map]
    change (H.map id ++ P.map Prod.snd).Perm U
    rw [List.map_id];exact (r.append_left H).trans partition
  · unfold L;rw [List.flatMap_append,direct_pay,idle_pay,List.append_nil]

end BHPT.PathCase.Engine
