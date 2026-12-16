module
public import ErdosPosa.Graph

@[expose] public section
namespace ErdosPosa

/-- Retirement in the currently active induced region `R`. List length bounds
the size of the separator; duplicates are allowed but never necessary. -/
structure Retirement {V P : Type} (H : Graph P) (G : Graph V)
    (R : Region V) (cost : Nat) where
  inside : Region V
  boundary : List V
  size : boundary.length ≤ cost
  inside_active : ∀ ⦃v⦄, inside v → R v
  separate : ∀ ⦃v⦄, inside v → v ∉ boundary
  closed : ∀ ⦃u v⦄, inside u → R v → G.adj u v → inside v ∨ v ∈ boundary
  free : ¬HasModel H G inside
  witness : Model H G
  located : witness.In (fun v => R v ∧ (inside v ∨ v ∈ boundary))

def Retirement.rest {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {cost : Nat} (d : Retirement H G R cost) : Region V :=
  fun v => R v ∧ ¬d.inside v ∧ v ∉ d.boundary

def Retirement.extend {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {cost k : Nat} (d : Retirement H G R cost) (p : Packing H G d.rest k) :
    Packing H G R (k+1) where
  model := Fin.cases d.witness p.model
  within := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro v hv
      exact (d.located hv).1
    · intro v hv
      exact (p.within j hv).1
  disjoint := by
    intro i j v
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _ _
        rfl
      · intro ha hb
        exact False.elim ((d.located ha).2.elim (p.within b hb).2.1 (p.within b hb).2.2)
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro ha hb
        exact False.elim ((d.located hb).2.elim (p.within a ha).2.1 (p.within a ha).2.2)
      · intro ha hb
        exact congrArg Fin.succ (p.disjoint ha hb)

theorem Retirement.reassemble {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {cost : Nat} (d : Retirement H G R cost) (hc : Connected H)
    {Z : List V} (hz : Cover H G d.rest Z) : Cover H G R (d.boundary ++ Z) := by
  intro ⟨M, hM⟩
  have havoid : ∀ ⦃v⦄, M.support v → R v ∧ v ∉ d.boundary ∧ v ∉ Z := by
    intro v hv
    have h := hM hv
    exact ⟨h.1, fun hb => h.2 (List.mem_append_left Z hb),
      fun hzv => h.2 (List.mem_append_right d.boundary hzv)⟩
  by_cases ex : ∃ v, M.support v ∧ d.inside v
  · obtain ⟨v,hv,hin⟩ := ex
    apply d.free
    refine ⟨M, M.propagate hc (fun hu hw he => ?_) hv hin⟩
    exact (d.closed hu (havoid hw).1 he).elim id (fun hb => False.elim ((havoid hw).2.1 hb))
  · apply hz
    refine ⟨M, ?_⟩
    intro v hv
    exact ⟨⟨(havoid hv).1, fun hin => ex ⟨v,hv,hin⟩, (havoid hv).2.1⟩, (havoid hv).2.2⟩

theorem cover_of_retirement {V P : Type} {H : Graph P} {G : Graph V}
    (hc : Connected H) {cost : Nat}
    {R : Region V}
    (retire : ∀ S, (∀ ⦃v⦄, S v → R v) → HasModel H G S →
      Nonempty (Retirement H G S cost))
    (k : Nat) (S : Region V) (hS : ∀ ⦃v⦄, S v → R v)
    (hk : ¬Nonempty (Packing H G S (k+1))) :
    ∃ Z : List V, Z.length ≤ cost*k ∧ Cover H G S Z := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    intro ⟨M,hM⟩
    apply hk
    exact ⟨{
      model := fun _ => M
      within := fun _ v hv => (hM hv).1
      disjoint := fun {i j _} _ _ => Fin.ext (by have := i.isLt; have := j.isLt; omega)
    }⟩
  | succ k ih =>
    by_cases hm : HasModel H G S
    · obtain ⟨d⟩ := retire S hS hm
      have hp : ¬Nonempty (Packing H G d.rest (k+1)) :=
        fun ⟨p⟩ => hk ⟨d.extend p⟩
      obtain ⟨Z,hZ,hcover⟩ := ih d.rest (fun {_} hv => hS hv.1) hp
      refine ⟨d.boundary ++ Z, ?_, d.reassemble hc hcover⟩
      simp only [List.length_append, Nat.mul_succ]
      have hd := d.size
      omega
    · exact ⟨[], by simp, fun ⟨M,hM⟩ => hm ⟨M, fun {_} hv => (hM hv).1⟩⟩

end ErdosPosa
