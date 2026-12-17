module
public import BHPT.PathChestStoredRoutes

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

variable (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns)

theorem receiptSub (q : J.FReceipt G L S M) (sub : G.edges ⊆ H.edges) :
    q.terminal.residual.edges ⊆ H.edges := by
  rw [q.actual]
  exact fun _ h => sub (q.complete.current_sub h)

namespace BridgeE

def chosen (T : BridgeE L S M H) : q.terminal.Task :=
  ⟨T.key, by rw [q.pending];exact T.listed⟩

def armPair (T : BridgeE L S M H) : q.terminal.AnchoredOuter (chosen q T) H where
  arm := T.arm
  start := T.start
  finish := T.finish
  leftStored i := by rw [q.kept];exact T.leftStored i
  rightStored i := by rw [q.kept];exact T.rightStored i

end BridgeE

namespace Staged

structure Covers (P : Staged J L S M H k) (D : Run H k) : Prop where
  site : ∀ x, D.interior x → P.stored x ∨ ∃ a, P.key = some a ∧ newSite q R a x
  edge : ∀ e, e∈D.edges → e∈P.storedEdges ∨ ∃ a, P.key = some a ∧ newEdge q R a e

theorem unaligned (sub : G.edges ⊆ H.edges) (P : Staged J L S M H k) :
    ∃ D : Run H k, aligned (D.site 0) (D.site (Fin.last k)) P.first P.last ∧ Covers q R P D := by
  cases P with
  | retained T =>
    exact ⟨T,.inl ⟨rfl,rfl⟩,fun _ m => .inl m,fun _ m => .inl m⟩
  | bridge T =>
    let B := T.armPair q
    let U := receiptSub q sub
    refine ⟨B.complete R U,.inl ⟨B.complete_start R U,B.complete_finish R U⟩,?_,?_⟩
    · intro x hx
      rcases B.complete_interior R U hx with a|a|a
      · exact .inl (.inl a)
      · exact .inl (.inr a)
      · exact .inr ⟨.inl T.key,rfl,T.chosen q,rfl,a⟩
    · intro e he
      rw [B.complete_edges] at he
      rcases List.mem_append.mp he with h|h
      · rcases List.mem_append.mp h with p|p
        · exact .inl (List.mem_append_left _ p)
        · exact .inr ⟨.inl T.key,rfl,T.chosen q,rfl,p⟩
      · exact .inl (List.mem_append_right _ h)
  | long i =>
    have hit := q.allOriginal.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hit
    refine ⟨f.trace.lift sub,f.direction,?_,?_⟩
    · exact fun _ h => .inr ⟨.inr f.id,rfl,f,hf,rfl,h⟩
    · intro e he
      rw [Run.lift_edges] at he
      exact .inr ⟨.inr f.id,rfl,f,hf,rfl,he⟩

end Staged

end BHPT.PathCase.StageG
