module
public import BHPT.PathChestMarch

@[expose] public section

/-! Directed paths of a chosen length at least two, using fresh
physical labels for every intermediate vertex. Distinctness here
is stronger than role-labelled distinctness. -/
namespace BHPT.PathCase.Engine
variable {b D n : Nat} {E : ArcStock b}
  {x y : Site b} {ban : List (Fin b)} {M : List (Site b)}

def finish (c : Role) : Nat → Role
  | 0 => c
  | k+1 => finish c.next k

structure Route (E : ArcStock b) (ban : List (Fin b))
    (x y : Site b) (n : Nat) (M : List (Site b)) : Prop where
  count : M.length + 1 = n
  once : (M.map Prod.snd).Nodup
  avoids : ∀ z ∈ M, z.2 ∉ ban
  along : span x y M ⊆ E

theorem Route.weak (q : Route E ban x y n M) {B} (h : B ⊆ ban) :
    Route E B x y n M :=
  ⟨q.count,q.once,fun z m i => q.avoids z m (h i),q.along⟩

theorem Route.separates (p : Route E ban x y n M) {i} (hi : i ∈ ban) :
    i ∉ M.map Prod.snd := by
  intro mem
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp mem
  exact p.avoids _ m hi

theorem Route.planted (p : Route E ban x y n M) (old : x.2 ∈ ban) (steps : 2 ≤ n) :
    Planted E ban n (span x y M) := by
  refine ⟨p.along,nodup_of_key (k:=Prod.fst) ?_,?_,?_⟩
  · rw [span_tails]
    apply nodup_of_key (k:=Prod.snd)
    rw [List.map_cons]
    exact List.nodup_cons.mpr ⟨p.separates old,p.once⟩
  · rw [span_length,p.count];exact Nat.le_refl _
  · intro e he
    cases M with
    | nil => have t := p.count; simp at t;omega
    | cons a M =>
      rw [span] at he
      rcases List.mem_cons.mp he with h|h
      · subst e
        exact .inr (p.avoids _ (List.mem_cons_self ..))
      · have h' : e.1 ∈ (span a y M).map Prod.fst := List.mem_map.mpr ⟨e,h,rfl⟩
        rw [span_tails] at h'
        exact .inl (p.avoids _ h')

theorem connect (ok : Valid E) (rich : Reach E D) (x y : Site b)
    (ban : List (Fin b)) (n : Nat) (lo : 2 ≤ n)
    (eq : finish x.1 n = y.1)
    (target : y.2 ∈ ban) (sep : x.2 ≠ y.2) (room : ban.length + n ≤ D) :
    ∃ M, Route E ban x y n M := by
  induction n generalizing x ban with
  | zero => omega
  | succ n ih =>
    by_cases last : n = 1
    · subst n
      change x.1.next.next = y.1 at eq
      have h : Admissible x.1.next [x,y] := by
        refine ⟨by simp,by simp [sep],?_⟩
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl
        · exact Role.neq _
        · rw [← eq];exact Ne.symm (Role.neq _)
      obtain ⟨z,hz,q⟩ := choose_site rich _ _ h ban (by omega)
      let v : Site b := (x.1.next,z)
      have edge : (x,v) ∈ E := (directed_link ok rfl).mp
        ((symm_link E x v).trans (q x (by simp)))
      have edge' : (v,y) ∈ E := (directed_link ok eq).mp (q y (by simp))
      refine ⟨[v],rfl,by simp,?_,?_⟩
      · intro a ha; rw [List.mem_singleton.mp ha];exact hz
      · intro e he
        simp only [span,List.mem_cons,List.not_mem_nil,or_false] at he
        exact he.elim (fun t => t.symm ▸ edge) (fun t => t.symm ▸ edge')
    · have h : Admissible x.1.next [x] := by
        refine ⟨by simp,by simp,fun v hv => ?_⟩
        rw [List.mem_singleton.mp hv]
        exact Role.neq _
      obtain ⟨z,hz,q⟩ := choose_site rich _ _ h ban (by omega)
      let v : Site b := (x.1.next,z)
      have edge : (x,v) ∈ E := (directed_link ok rfl).mp
        ((symm_link E x v).trans (q x (by simp)))
      obtain ⟨M,hM⟩ := ih v (z::ban) (by omega) eq
        (List.mem_cons_of_mem _ target) (fun e => hz (by change v.2 ∈ ban;rw [e];exact target))
        (by rw [List.length_cons];omega)
      refine ⟨v::M,?_,?_,?_,?_⟩
      · rw [List.length_cons,hM.count]
      · rw [List.map_cons]
        exact List.nodup_cons.mpr ⟨hM.separates (List.mem_cons_self ..),hM.once⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|hm
        · exact hz
        · exact fun i => hM.avoids _ hm (List.mem_cons_of_mem _ i)
      · intro e he
        rw [span] at he
        rcases List.mem_cons.mp he with t|m
        · rw [t];exact edge
        · exact hM.along m

end BHPT.PathCase.Engine
