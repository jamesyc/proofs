module
public import BHPT.PathCaseEBook
public import BHPT.PathCaseCSweep

@[expose] public section

/-! Exact named physical block debits for E and no remaining
same-index edges after the complete reserved C sweep. -/
namespace BHPT.PathCase
open BHPT.SmallCore BHPT.AtomPrep

private theorem int_perm_sum {α : Type} (L R : List α) (h : L.Perm R) (f : α→Int) :
    (L.map f).sum=(R.map f).sum := by
  induction h with
  | nil => rfl
  | cons x y ih => simp [ih]
  | swap a b L => simp [Int.add_left_comm]
  | trans a b ih kh => exact ih.trans kh

private theorem int_flat_sum {α β : Type} (L : List α) (f : α→List β) (w : β→Int) :
    ((L.flatMap f).map w).sum=(L.map fun a => ((f a).map w).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

variable {m n t : Nat} {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C n} {G : Graph (hostOrder n)}

namespace EBook

variable (J : EBook A G t) (P : PaidOrdinaryAtoms J.roster.templates)

def debit (s : Bool) : Int := ((List.finRange t).map fun a => (J.word a).diag s).sum

theorem actual_debit (ok : ∀ R∈P.choices,J.roster.positionLegal R) (s : Bool) :
    ((J.paid P).map (J.edgeDiagonal s)).sum=J.debit s := by
  rw [paid,int_flat_sum,debit]
  have e (a : AtomChoice J.roster.templates) (h : a∈P.choices) :
      ((a.edges.map (J.edgeDiagonal s)).sum)=(J.word a.1).diag s := by
    obtain ⟨a,aR⟩ := a
    rw [show AtomChoice.edges (⟨a,aR⟩ : AtomChoice J.roster.templates)=(J.installed P a).edges by
      change aR.edges=(J.roster.paidRun P a).edges
      rw [J.roster.actualEdges]
      exact congrArg AtomRealization.edges (P.pick_eq a aR h)]
    exact J.installed_diag P ok a s
  rw [List.map_congr_left e]
  change (P.choices.map ((fun a => (J.word a).diag s) ∘ Sigma.fst)).sum=_
  rw [←List.map_map]
  exact int_perm_sum _ _ P.allJobs _

def paidEdgesSome (s : Bool) : List (Edge (hostOrder n)) :=
  (J.paid P).filter fun e => J.side e.low==s && J.side e.high==s

theorem diag_ledger (ok : ∀ R∈P.choices,J.roster.positionLegal R) (s : Bool) :
    ((J.after P).edges.map (J.edgeDiagonal s)).sum+J.debit s =
      (G.edges.map (J.edgeDiagonal s)).sum := by
  have h := int_perm_sum _ _ (J.ledger P) (J.edgeDiagonal s)
  rw [List.map_append,List.sum_append,J.actual_debit P ok] at h
  exact (Int.add_comm _ _).trans h

private theorem int_sum_on (L : List α) (b : α→Bool) :
    (L.map fun a => if b a then (1:Int) else 0).sum=((L.countP b:Nat):Int) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases e : b a <;> simp [e,ih] <;> omega

theorem cast_block (W : List (Edge (hostOrder n))) (s : Bool) :
    (W.map (J.edgeDiagonal s)).sum=((W.countP (fun e => J.side e.low==s && J.side e.high==s):Nat):Int) := by
  have e (a : Edge (hostOrder n)) : J.edgeDiagonal s a = if J.side a.low==s && J.side a.high==s then 1 else 0 := by
    simp only [edgeDiagonal,EFlip.diagonal]
    cases J.side a.low <;> cases J.side a.high <;> cases s <;> decide
  rw [List.map_congr_left (fun a _ => e a),int_sum_on]

theorem exact_blocks (ok : ∀ R∈P.choices,J.roster.positionLegal R) :
    let b (s : Bool) (H : Graph (hostOrder n)) : Int := ↑(H.edges.countP fun e => J.side e.low==s && J.side e.high==s)
    ∀ s,b s (J.after P)+J.debit s=b s G := by
  intro b s
  have h := J.diag_ledger P ok s
  rw [J.cast_block,J.cast_block] at h
  exact h

end EBook

namespace CPrecharge.Work
variable {v g : Nat} {G : Graph v}

theorem residual_edges {W : List (Work G g)} (B : List (Bill (G:=G) (g:=g)))
    (planned : plannedEdges W⊆physical (entries B))
    (p : Edge v→Prop)
    (held : ∀ e∈G.edges,p e→e∈plannedEdges W) :
    ∀ e∈(GraphRemainder G (physical (entries B))).edges,¬p e := by
  intro e he h
  have q := Hall.mem_without.mp he
  exact q.2 (planned (held e q.1 h))

end CPrecharge.Work
end BHPT.PathCase
