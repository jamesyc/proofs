module
public import BHPT.PathChestHoles

@[expose] public section

/-! One-site stars and two-site forks. The underlying port is
oriented in its legal direction, not necessarily away from the
variable label. Distinct leaves and distinct centres give distinct
resources even if they share the same physical index. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins
variable {b : Nat} {c : Role} {u w : Site b} {x y : Fin b}
  {M L : List (Fin b)} {E : ArcStock b}

def port (c : Role) (u : Site b) (x : Fin b) : EdgeRef b :=
  if c.next = u.1 then (c,x,u.2) else (u.1,u.2,x)

theorem opposite (h : c ≠ u.1) (n : c.next ≠ u.1) : u.1.next = c := by
  rcases u with ⟨q,z⟩
  cases c <;> cases q <;> simp [Role.next] at h n ⊢

theorem wire_mem (h : u ∈ sites M) (hx : x ∈ M) :
    port c u x ∈ board M := by
  have v := at_site.mp h
  rw [board_mem,port]
  split <;> simp [hx,v]

theorem wire_eq (h : c ≠ u.1) (g : c ≠ w.1) :
    port c u x = port c w y ↔ u = w ∧ x = y := by
  constructor
  · intro a
    apply And.intro
    · rcases u with ⟨q,z⟩;rcases w with ⟨r,t⟩
      unfold port at a
      split at a <;> split at a <;> simp only [Prod.mk.injEq] at a ⊢ <;> grind
    · unfold port at a
      split at a <;> split at a <;> simp only [Prod.mk.injEq] at a <;> grind
  · rintro ⟨rfl,rfl⟩;rfl

theorem wire_read {D : List (Trio b)} (val : Valid E) (ok : Valid (residual E D))
    (h : c ≠ u.1) (x : Fin b) :
    (hole E (port c u x)).read D = linked (residual E D) (c,x) u := by
  rw [hole_read val ok,port]
  split
  · next e => simp only [contact,e]
  · next n => simp only [contact,opposite h n,symm_link _ u (c,x)]

def star (E : ArcStock b) (c : Role) (u : Site b) (L : List (Fin b)) : Check b :=
  L.map (fun x => [hole E (port c u x)])

def fork (E : ArcStock b) (c : Role) (u w : Site b) (L : List (Fin b)) : Check b :=
  L.map (fun x => [hole E (port c u x),hole E (port c w x)])

theorem star_keys : keys (star E c u L) = L.map (port c u) := by
  rw [star,keys,List.flatMap_map]
  exact List.map_eq_flatMap.symm

theorem fork_keys :
    keys (fork E c u w L) = L.flatMap (fun x => [port c u x,port c w x]) := by
  simp only [fork,keys,List.flatMap_map,List.map_cons,List.map_nil,hole]

theorem star_clean (E : ArcStock b) (nd : L.Nodup) (sub : L ⊆ M)
    (h : c ≠ u.1) (hu : u ∈ sites M) : Clean M (star E c u L) := by
  constructor
  · rw [star,List.length_map];exact nd.length_le_of_subset sub
  · intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht;exact show 1 ≤ 2 by decide
  · rw [star_keys]
    exact nodup_key nd (fun _ _ _ _ e => ((wire_eq h h).mp e).2)
  · rw [star_keys]
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact wire_mem hu (sub hx)

theorem fork_simple (nd : L.Nodup) (h : c ≠ u.1) (g : c ≠ w.1) (ne : u ≠ w) :
    (L.flatMap (fun x => [port c u x,port c w x])).Nodup := by
  rw [List.Nodup,List.pairwise_flatMap]
  constructor
  · intro x _
    exact List.nodup_cons.mpr ⟨by simp [wire_eq h g,ne],by simp⟩
  · apply List.Pairwise.imp _ nd
    intro x y n q hq r hr eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq hr
    rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;>
      exact n ((wire_eq (by assumption) (by assumption)).mp eq).2

theorem fork_clean (E : ArcStock b) (nd : L.Nodup) (sub : L ⊆ M)
    (h : c ≠ u.1) (g : c ≠ w.1) (ne : u ≠ w)
    (hu : u ∈ sites M) (hw : w ∈ sites M) : Clean M (fork E c u w L) := by
  constructor
  · rw [fork,List.length_map];exact nd.length_le_of_subset sub
  · intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht; exact Nat.le_refl _
  · rw [fork_keys];exact fork_simple nd h g ne
  · rw [fork_keys]
    intro e he
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact wire_mem hu (sub hx)
    · exact wire_mem hw (sub hx)

end BHPT.PathCase.Engine.Round
