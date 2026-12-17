module
public import BHPT.PathChestWiring

@[expose] public section

/-! Each compatible pairing of leads has length six or nine.
In particular, connections through a requested core edge use
the same reserved leads as connections through a single point. -/
namespace BHPT.PathCase.Engine
variable {b : Nat} {E U : ArcStock b} {h : Site b} {ban : List (Fin b)}
  {I O : Leads b} {e f : Dart (Site b)}

theorem valid_append {A B : ArcStock b} (v : Valid A) (w : Valid B) :
    Valid (A++B) := fun e he => (List.mem_append.mp he).elim (v e) (w e)

theorem separated_loop {L M : List (Site b)} {x y : Site b} {n m : Nat}
    (p : Route E ban h x n L)
    (q : Route E ban y h m M)
    (sep : Separate L M) (K : List (Site b))
    (old : ∀ z ∈ h::K, z.2 ∈ ban)
    (distinct : ((h::K).map Prod.snd).Nodup) :
    ((h::(L ++ (K ++ M))).map Prod.snd).Nodup := by
  have perm : ((h::L)++(K++M)).Perm ((h::K)++(L++M)) :=
    List.Perm.cons h (List.perm_append_comm_assoc L K M)
  apply ((perm.map Prod.snd).symm.nodup)
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨distinct,sep.nodup p.once q.once,?_⟩
  intro x hx y hy eq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
  have inb : c.2 ∈ ban := eq ▸ old a ha
  rcases List.mem_append.mp hc with left|right
  · exact p.avoids c left inb
  · exact q.avoids c right inb

theorem through_edge (ok : Valid E) (root : h.1 = .x)
    (old : h.2 ∈ ban) (ticket : Tickets h ban U)
    (wire : Wiring E h ban U I O) (me : e ∈ U) (oe : ordered e) :
    Rim (leadIn h I e ++ ([e] ++ leadOut h O e)) := by
  have p := wire.incoming e me
  have q := wire.outgoing e me
  let L := I e ++ e.1 :: e.2 :: O e
  have arc : span e.1 h (e.2 :: O e) = [e] ++ leadOut h O e := by rw [span];rfl
  have stock : span h h L = leadIn h I e ++ ([e] ++ leadOut h O e) := by
    unfold L; rw [span_join,arc];rfl
  rw [← stock]
  apply closed_rim h L root
  · have s : forward e.1.1 + 1 + back e.2.1 = 6 ∨ forward e.1.1 + 1 + back e.2.1 = 9 := by
      rw [← oe.1]
      cases e.1.1 <;> decide
    unfold L
    rw [List.length_append,List.length_cons,List.length_cons]
    have pc := p.count
    have qc := q.count
    omega
  · obtain ⟨m,n,a,c⟩ := ticket _ me
    exact separated_loop p q (wire.apart e me e me) [e.1,e.2]
      (by intro z hz
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl|rfl|rfl
          · exact old
          · exact m
          · exact n)
      (by simp [a,c,oe.2])
  · rw [stock]
    exact valid_append (fun _ a => ok _ (p.along a))
      (valid_append (fun _ m => (List.mem_singleton.mp m).symm ▸ oe) (fun _ a => ok _ (q.along a)))

theorem through_point (ok : Valid E) (root : h.1 = .x)
    (old : h.2 ∈ ban) (ticket : Tickets h ban U)
    (wire : Wiring E h ban U I O) (me : e ∈ U) (mf : f ∈ U) (matchAt : e.1 = f.2) :
    Rim (leadIn h I e ++ leadOut h O f) := by
  have p := wire.incoming e me
  have q := wire.outgoing f mf
  let L := I e ++ e.1 :: O f
  have stock : span h h L = leadIn h I e ++ leadOut h O f := by
    unfold L leadIn leadOut; rw [span_join,matchAt]
  rw [← stock]
  apply closed_rim h L root
  · have s : forward e.1.1 + back f.2.1 = 6 := by
      rw [matchAt]; cases f.2.1 <;> decide
    unfold L; rw [List.length_append,List.length_cons]
    have pc := p.count
    have qc := q.count
    exact .inl (by omega)
  · have t := ticket e me
    exact separated_loop p q (wire.apart e me f mf) [e.1]
      (by intro z hz
          rcases List.mem_cons.mp hz with eq|mem
          · rw [eq];exact old
          · rw [List.mem_singleton.mp mem];exact t.1)
      (by simp [t.2.2.1])
  · rw [stock]
    exact valid_append (fun _ a => ok _ (p.along a)) (fun _ a => ok _ (q.along a))

end BHPT.PathCase.Engine
