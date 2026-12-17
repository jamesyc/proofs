module
public import BHPT.PathChestReach

@[expose] public section

/-! Bounded backward-degree extension in a cyclic host.  Labels
of anchors are fixed in advance. They may be on a forbidden list;
only the new positions must avoid it. All new contacts are realized
in the correct directed order, including edges to multiple anchors. -/

namespace BHPT.PathCase.Engine

def predecessors (L : Stock Nat) (i : Nat) :=
  (List.range i).filter fun x => decide ((x,i) ∈ L ∨ (i,x) ∈ L)

theorem pred_mem {L : Stock Nat} {i x : Nat} :
    x ∈ predecessors L i ↔ x < i ∧ ((x,i) ∈ L ∨ (i,x) ∈ L) := by
  simp [predecessors]

def fits (start stop : Nat) (paint : Nat → Role) (e : Dart Nat) : Bool :=
  decide (e.1 < stop ∧ e.2 < stop ∧ (start ≤ e.1 ∨ start ≤ e.2) ∧
    (paint e.1).next = paint e.2)

structure Pattern where
  start : Nat
  stop : Nat
  paint : Nat → Role
  lines : Stock Nat
  size : start ≤ stop
  legal : lines.all (fits start stop paint) = true
  simple : lines.Nodup
  sparse : (List.range stop).all (fun i =>
    decide ((predecessors lines i).length ≤ 8)) = true

namespace Pattern
variable {b D i : Nat} {E : ArcStock b} {P : Pattern}
    {seed f : Nat → Site b} {ban : List (Fin b)}

theorem ends (P : Pattern) {x y : Nat} (h : (x,y) ∈ P.lines) :
    x < P.stop ∧ y < P.stop ∧ (P.start ≤ x ∨ P.start ≤ y) ∧
      (P.paint x).next = P.paint y :=
  of_decide_eq_true (List.all_eq_true.mp P.legal _ h)

theorem distinct (P : Pattern) {x y : Nat} (h : (x,y) ∈ P.lines) :
    P.paint x ≠ P.paint y := fun eq =>
  Role.neq _ ((P.ends h).2.2.2.trans eq.symm)

structure Partial (P : Pattern) (E : ArcStock b) (seed : Nat → Site b)
    (ban : List (Fin b)) (i : Nat) (f : Nat → Site b) : Prop where
  full : P.start ≤ i
  bound : i ≤ P.stop
  fixed : ∀ a, a < P.start → f a = seed a
  colors : ∀ a, a < i → (f a).1 = P.paint a
  different : ∀ a, a < i → ∀ d, d < i → (f a).2 = (f d).2 → a = d
  unused : ∀ a, P.start ≤ a → a < i → (f a).2 ∉ ban
  edges : ∀ x y, (x,y) ∈ P.lines → x < i → y < i → (f x,f y) ∈ E

theorem empty (P : Pattern) (E : ArcStock b) (seed : Nat → Site b) (ban : List (Fin b))
    (color : ∀ a, a < P.start → (seed a).1 = P.paint a)
    (inj : ∀ a, a < P.start → ∀ d, d < P.start → (seed a).2 = (seed d).2 → a = d) :
    P.Partial E seed ban P.start seed := by
  refine ⟨Nat.le_refl _,P.size,fun _ _ => rfl,color,inj,?_,?_⟩
  · intro i _ _; omega
  · intro x y h _ _
    have h' := (P.ends h).2.2.1
    omega

def marked (f : Nat → Site b) (i : Nat) :=
  (List.range i).map fun x => (f x).2

theorem Partial.neighbors (p : P.Partial E seed ban i f) (more : i < P.stop) :
    Admissible (P.paint i) ((predecessors P.lines i).map f) := by
  constructor
  · rw [List.length_map]
    exact of_decide_eq_true (List.all_eq_true.mp P.sparse _ (List.mem_range.mpr more))
  constructor
  · rw [List.map_map]
    apply nodup_key ((List.nodup_range).filter _)
    intro a ha c hc e
    exact p.different a (pred_mem.mp ha).1 c (pred_mem.mp hc).1 e
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    rw [p.colors _ (pred_mem.mp ha).1]
    rcases (pred_mem.mp ha).2 with e|e
    · exact (P.distinct e).symm
    · exact P.distinct e

theorem Partial.step (p : P.Partial E seed ban i f)
    (more : i < P.stop) (valid : Valid E) (rich : Reach E D)
    (room : ban.length + P.stop ≤ D) :
    ∃ g, P.Partial E seed ban (i+1) g := by
  have small : (ban ++ marked f i).length < D := by
    rw [List.length_append,marked,List.length_map,List.length_range]; omega
  obtain ⟨z,hz,adj⟩ := choose_site rich _ _ (p.neighbors more) _ small
  have fresh (x : Nat) (hx : x < i) : z ≠ (f x).2 :=
    fun e => hz (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,e.symm⟩)))
  let g (x : Nat) : Site b := if x = i then (P.paint i,z) else f x
  have old (x : Nat) (hx : x < i) : g x = f x := ite_eq_right (Nat.ne_of_lt hx)
  have now : g i = (P.paint i,z) := ite_eq_left rfl
  have earlier (x : Nat) (hx : x < i) (h : (x,i) ∈ P.lines ∨ (i,x) ∈ P.lines) :
      linked E (g i) (g x) = true := by
    rw [now,old _ hx]
    exact adj _ (List.mem_map.mpr ⟨x,pred_mem.mpr ⟨hx,h⟩,rfl⟩)
  have colors (x : Nat) (hx : x < i+1) : (g x).1 = P.paint x := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with e|rfl
    · rw [old x e,p.colors x e]
    · rw [now]
  refine ⟨g,Nat.le.step p.full,more,?_,colors,?_,?_,?_⟩
  · intro a ha
    rw [old _ (Nat.lt_of_lt_of_le ha p.full),p.fixed a ha]
  · intro a ha c hc e
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with x|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with y|rfl
    · rw [old _ x,old _ y] at e
      exact p.different _ x _ y e
    · rw [old _ x,now] at e
      exact False.elim (fresh _ x e.symm)
    · rw [now,old _ y] at e
      exact False.elim (fresh _ y e)
    · rfl
  · intro a low hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with e|rfl
    · rw [old _ e]
      exact p.unused _ low e
    · rw [now]
      exact fun h => hz (List.mem_append.mpr (.inl h))
  · intro x y h hx hy
    have d : (g x).1.next = (g y).1 := by
      rw [colors _ hx,colors _ hy]; exact (P.ends h).2.2.2
    apply (directed_link valid d).mp
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with a|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with c|rfl
    · apply (directed_link valid d).mpr
      rw [old _ a,old _ c]
      exact p.edges _ _ h a c
    · rw [symm_link]; exact earlier _ a (.inl h)
    · exact earlier _ c (.inr h)
    · exact False.elim (P.distinct h rfl)

theorem extend (P : Pattern) (seed : Nat → Site b) (ban : List (Fin b))
    (valid : Valid E) (rich : Reach E D) (room : ban.length + P.stop ≤ D)
    (color : ∀ a, a < P.start → (seed a).1 = P.paint a)
    (inj : ∀ a, a < P.start → ∀ d, d < P.start → (seed a).2 = (seed d).2 → a = d) :
    ∃ g, P.Partial E seed ban P.stop g := by
  have work (n : Nat) (h : P.start + n ≤ P.stop) :
      ∃ g, P.Partial E seed ban (P.start + n) g := by
    induction n with
    | zero => exact ⟨seed,empty P E seed ban color inj⟩
    | succ n ih =>
      obtain ⟨f,p⟩ := ih (by omega)
      exact p.step h valid rich room
  have ht := P.size
  simpa only [Nat.add_sub_of_le ht] using work (P.stop-P.start) (by omega)

end Pattern
end BHPT.PathCase.Engine
