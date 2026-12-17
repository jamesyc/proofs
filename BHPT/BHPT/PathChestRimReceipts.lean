module
public import BHPT.PathChestGreedyRim

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

def straddling (I O : List (Fin b)) (a : Chip b) := outer O a.1 ∧ a.2 ∈ I

theorem apart {y z : Site b} (s : Split v) (hy : y.2 ∈ v.O) (hz : z.2 ∈ v.I) :
    y ≠ z := fun eq => s.not_inner hy ((congrArg Prod.snd eq).symm ▸ hz)

theorem single (s : Split v) {a : Chip b} (p : straddling v.I v.O a) :
    (wedge a).blocks.Nodup := by
  have f := apart (y:=a.1.1) (z:=tip a) s p.1.1 p.2
  have g := apart (y:=a.1.2) (z:=tip a) s p.1.2 p.2
  simp only [wedge,Face.blocks,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  exact ⟨fun h => h.elim (fun h => g h.2) (fun h => f h.1),
    fun h => g h.1,by simp⟩

theorem clash (s : Split v) {a c : Chip b} (p : straddling v.I v.O a)
    (q : straddling v.I v.O c) (ne : a.1 ≠ c.1) (h : compatible a c) :
    ∀ e ∈ (wedge a).blocks, ∀ f ∈ (wedge c).blocks, e ≠ f := by
  have x := apart (y:=a.1.1) (z:=tip c) s p.1.1 q.2
  have y := apart (y:=a.1.2) (z:=tip c) s p.1.2 q.2
  have x' := apart (y:=c.1.1) (z:=tip a) s q.1.1 p.2
  have y' := apart (y:=c.1.2) (z:=tip a) s q.1.2 p.2
  intro e he f hf eq
  rcases wedge_iff.mp he with rfl|rfl|rfl <;> rcases wedge_iff.mp hf with rfl|rfl|rfl
  · exact ne eq
  · exact y (congrArg Prod.snd eq)
  · exact x (congrArg Prod.fst eq)
  · exact y' (congrArg Prod.snd eq.symm)
  · exact h false (congrArg Prod.fst eq) (congrArg (fun e => e.2.2) eq)
  · exact y (congrArg Prod.fst eq)
  · exact x' (congrArg Prod.fst eq.symm)
  · exact x (congrArg Prod.snd eq)
  · exact h true (congrArg Prod.snd eq) (congrArg (fun e => e.1.2) eq)

theorem no_repeat (s : Split v) {B : List (Chip b)} (simple : (B.map Prod.fst).Nodup)
    (p : ∀ a ∈ B, straddling v.I v.O a) (q : B.Pairwise compatible) :
    (spend B).Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons a B ih =>
    have ⟨new,tail⟩ := List.nodup_cons.mp simple
    have ⟨safe,rest⟩ := List.pairwise_cons.mp q
    have ⟨pa,pb⟩ := List.forall_mem_cons.mp p
    unfold spend
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨single s pa,ih tail pb rest,?_⟩
    intro e he f hf
    obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp hf
    have ne : a.1 ≠ c.1 := fun e => new (List.mem_map.mpr ⟨c,hc,e.symm⟩)
    exact clash s pa (pb c hc) ne (safe c hc) e he f m

theorem rest_mem {B : List (Chip b)} {e : Rim b} :
    e ∈ rest E B ↔ e ∈ E ∧ e ∉ spend B := by simp [rest,Binary.complement]

theorem no_outer {B : List (Chip b)} (d : Draw E I O B) {e : Rim b}
    (he : e ∈ rest E B) : ¬ outer O e := by
  intro o
  have h : e ∈ B.map Prod.fst := d.chosen.symm ▸ rim_iff.mpr ⟨(rest_mem.mp he).1,o⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact (rest_mem.mp he).2 (List.mem_flatMap.mpr ⟨a,ha,wedge_iff.mpr (.inl rfl)⟩)

theorem kept (s : Split v) {B : List (Chip b)} (d : Draw E v.I v.O B)
    {e : Rim b} (he : e ∈ E) (a : e.1.2 ∈ v.I) (c : e.2.2 ∈ v.I) :
    e ∈ rest E B := by
  refine rest_mem.mpr ⟨he,?_⟩
  intro h
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  have k := (edge_mem d hq).2
  rcases wedge_iff.mp h with rfl|rfl|rfl
  · exact s.not_inner k.1 a
  · exact s.not_inner k.2 a
  · exact s.not_inner k.1 c

end BHPT.PathCase.Engine.Clear
