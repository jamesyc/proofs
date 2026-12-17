module
public import BHPT.PathChestProbeDiagonal

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {t f u : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {E : EBook I G t}
  {J : FProgram (hostOrder b) f u} {δ : Role → Rat} {z Δ : Rat}


def owed (E : EBook I G t) (s : Bool) :=
  (edgeDiag E.side G.edges s - E.debit s).toNat

def transverse (E : EBook I G t) :=
  G.edges.length - 7*t - owed E false - owed E true

/-- Density read **before** selecting any path through the E roster.
The active same-side denominator is b(b−1), not b². -/
def plannedPrice (E : EBook I G t) (δ : Role → Rat) :=
  rate (b:=b) (j:=j) (fun s => ratio (2*owed E s) (b*(b-1)))
    (ratio (transverse E) (b*b)) δ

theorem owed_exact (live : Live L G)
    (sl : ∀ i,E.side (L.left.toFun i)=false)
    (sr : ∀ i,E.side (L.right.toFun i)=true)
    (P : PaidOrdinaryAtoms E.roster.templates)
    (ok : ∀ x∈P.choices,E.roster.positionLegal x) (s : Bool) :
    owed E s=sideStock L (E.after P) s := by
  have paid : edgeDiag E.side (E.after P).edges s + E.debit s =
      edgeDiag E.side G.edges s := E.diag_ledger P ok s
  have actual : Live L (E.after P) := live.inherit_sub
    (fun _ h => (SmallCore.Hall.mem_without.mp h).1)
  rw [edge_stock actual _ sl sr] at paid
  unfold owed
  omega

theorem seven_volume (P : PaidOrdinaryAtoms E.roster.templates) :
    (E.paid P).length=7*t := by
  unfold EBook.paid
  rw [List.length_flatMap]
  have h (a : AtomChoice E.roster.templates) : a.edges.length=7 := by
    change a.2.edges.length=7
    exact (congrArg List.length (Piece.run_edges (E.roster.job a.1) a.2)).symm.trans
      (Run.edges_length _)
  have paid := P.allJobs.length_eq
  simp only [List.length_map,List.length_finRange] at paid
  rw [List.map_congr_left (fun a _ => h a),DegreeLedger.sum_map_const,paid]
  all_goals first | rfl | exact Nat.mul_comm ..

end BHPT.PathCase.StageG
