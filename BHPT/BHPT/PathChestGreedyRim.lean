module
public import BHPT.PathChestConflicts

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

structure Draw (E : ArcStock b) (I O : List (Fin b)) (B : List (Chip b)) : Prop where
  chosen : B.map Prod.fst = rim O E
  allowed : ∀ a ∈ B, acceptable E I a
  safe : B.Pairwise compatible

theorem greedy' (h : localCap E O ε) (ok : Valid E) (nd : I.Nodup)
    (many : rich E I O ε) (a : A.Nodup) (sub : A ⊆ rim O E) :
    ∃ B : List (Chip b), B.map Prod.fst = A ∧
      (∀ c ∈ B, acceptable E I c) ∧ B.Pairwise compatible := by
  induction A with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons e A ih =>
    have tail : A ⊆ rim O E := fun _ m => sub (List.mem_cons_of_mem _ m)
    have an := (List.nodup_cons.mp a).2
    obtain ⟨B,q,p,k⟩ := ih an tail
    obtain ⟨t,ht,safe⟩ := choose_tip h ok nd many (sub (List.mem_cons_self ..))
      (B:=B) (q.symm ▸ an) (q.symm ▸ tail)
    refine ⟨(e,t)::B,by rw [List.map_cons,q],?_,List.pairwise_cons.mpr ⟨safe,k⟩⟩
    exact List.forall_mem_cons.mpr ⟨ht,p⟩

theorem greedy (h : localCap E O ε) (ok : Valid E) (nd : I.Nodup)
    (many : rich E I O ε) (simple : E.Nodup) :
    ∃ B, Draw E I O B := by
  obtain ⟨B,p,q,k⟩ := greedy' h ok nd many (A:=rim O E)
    (simple.filter _) (fun _ m => m)
  exact ⟨B,p,q,k⟩

/-- The missing role of a valid outer edge. -/
def tip (a : Chip b) : Site b := (a.1.1.1.prev, a.2)

def wedge (a : Chip b) : Face (Site b) := ⟨a.1.1,a.1.2,tip a⟩
def spend (B : List (Chip b)) := B.flatMap (fun a => (wedge a).blocks)
def rest (E : ArcStock b) (B : List (Chip b)) := Binary.complement E (spend B)

theorem spend_tiled (B : List (Chip b)) : Tiled (spend B) :=
  ⟨B.map wedge,by rw [List.flatMap_map]; exact List.Perm.refl _⟩

theorem edge_mem {B : List (Chip b)} (d : Draw E I O B) {a : Chip b} (h : a ∈ B) :
    a.1 ∈ E ∧ outer O a.1 :=
  rim_iff.mp (d.chosen ▸ (List.mem_map.mpr ⟨a,h,rfl⟩ : a.1 ∈ B.map Prod.fst))

theorem wedge_iff {a : Chip b} {e : Rim b} :
    e ∈ (wedge a).blocks ↔
      e = a.1 ∨ e = (a.1.2,tip a) ∨ e = (tip a,a.1.1) := by
  simp [Face.blocks,wedge]

theorem paid_conditions {B : List (Chip b)} (d : Draw E I O B)
    (ok : Valid E) {a : Chip b} (ha : a ∈ B) :
    (wedge a).blocks ⊆ E := by
  have start := (edge_mem d ha).1
  have sight := (d.allowed a ha).2
  change canSee E (tip a).1 [a.1.1,a.1.2] (tip a).2 = true at sight
  simp only [canSee,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at sight
  intro e he
  rcases wedge_iff.mp he with rfl|rfl|rfl
  · exact start
  · have roles : a.1.2.1.next = (tip a).1 := by rw [← (ok _ start).1];rfl
    exact (directed_link ok roles).mp ((symm_link ..).trans sight.2)
  · exact (directed_link ok a.1.1.1.prev_next).mp sight.1

theorem spend_sub {B : List (Chip b)} (d : Draw E I O B) (ok : Valid E) :
    spend B ⊆ E := by
  intro e he
  obtain ⟨_,ha,p⟩ := List.mem_flatMap.mp he
  exact paid_conditions d ok ha p

end BHPT.PathCase.Engine.Clear
