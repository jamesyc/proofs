module
public import BHPT.SmallCoreRoundWeights

@[expose] public section

/-! Deterministic first-kind safe pairs. Each actual original pair owns
its two incidence copies and chooses its first side once. The choice
also rounds every block's first-kind incident count simultaneously. -/
namespace BHPT.SmallCore.SafePairs

structure Pairs (l p : Nat) where
  lo : Fin p→Fin l
  hi : Fin p→Fin l
  ordered : ∀ e,(lo e).val<(hi e).val

def graphPairs (G : Graph l) : Pairs l G.edges.length where
  lo := fun e => (G.edges.get e).low
  hi := fun e => (G.edges.get e).high
  ordered := fun e => (G.edges.get e).property

open BipartiteCopies

namespace Pairs
variable {l p : Nat} (A : Pairs l p)

def lowerInc (e : Fin p) : Fin (p+p) := e.castAdd p
def upperInc (e : Fin p) : Fin (p+p) := e.natAdd p

def incidence : BipartiteCopies p l (p+p) :=
  ⟨Fin.addCases id id, Fin.addCases A.lo A.hi⟩

def incidenceNumerator (small : Fin p→Bool) : Fin (p+p)→Nat :=
  Fin.addCases (fun e => if small e then 1 else 0) (fun e => if small e then 1 else 0)

def degreePart (which : Fin p→Fin l) (small : Fin p→Bool) (x : Fin l) : Nat :=
  Series (fun e => if which e=x then if small e then 1 else 0 else 0)

def smallDegree (small : Fin p→Bool) (x : Fin l) : Nat :=
  degreePart A.lo small x+degreePart A.hi small x

theorem incidence_left_mass (small : Fin p→Bool) (e : Fin p) :
    A.incidence.weightedLeft (incidenceNumerator small) e=if small e then 2 else 0 := by
  rw [A.incidence.weighted_left_series,series_split_fin (l:=p) (r:=p)]
  simp only [incidence,incidenceNumerator,Fin.addCases_left,Fin.addCases_right,id_eq]
  have funEq : (fun a : Fin p => if a=e then (if small a then (1:Nat) else 0) else 0) =
      (fun a : Fin p => if e=a then (if small e then (1:Nat) else 0) else 0) := by
    funext a
    by_cases h : e=a
    · subst a
      simp
    · have no : a≠e := fun q => h q.symm
      simp [h,no]
  rw [funEq,series_point]
  cases small e <;> decide

theorem incidence_right_mass (small : Fin p→Bool) (x : Fin l) :
    A.incidence.weightedRight (incidenceNumerator small) x=A.smallDegree small x := by
  rw [A.incidence.weighted_right_series,series_split_fin (l:=p) (r:=p)]
  simp only [incidence,incidenceNumerator,Fin.addCases_left,Fin.addCases_right,smallDegree,degreePart]

def lowFirst (K : List (Fin (p+p))) (e : Fin p) : Bool := decide (lowerInc e∈K)
def highFirst (K : List (Fin (p+p))) (e : Fin p) : Bool := decide (upperInc e∈K)

theorem incidence_left_count (K : List (Fin (p+p))) (nd : K.Nodup) (e : Fin p) :
    (bucket K A.incidence.left e).length =
      (if lowFirst K e then 1 else 0)+(if highFirst K e then 1 else 0) := by
  rw [indicator_degree K nd,series_split_fin (l:=p) (r:=p)]
  simp only [incidence,Fin.addCases_left,Fin.addCases_right,id_eq]
  have lo : (fun a : Fin p => if a=e then (if a.castAdd p∈K then (1:Nat) else 0) else 0) =
      (fun a : Fin p => if e=a then (if lowFirst K e then (1:Nat) else 0) else 0) := by
    funext a
    by_cases h : e=a
    · subst a
      by_cases m : e.castAdd p∈K <;> simp [lowFirst,lowerInc,m]
    · have no : a≠e := fun q => h q.symm
      simp [h,no]
  have hi : (fun a : Fin p => if a=e then (if a.natAdd p∈K then (1:Nat) else 0) else 0) =
      (fun a : Fin p => if e=a then (if highFirst K e then (1:Nat) else 0) else 0) := by
    funext a
    by_cases h : e=a
    · subst a
      simp [highFirst,upperInc]
    · have no : a≠e := fun q => h q.symm
      simp [h,no]
  rw [lo,hi,series_point,series_point]

structure SmallSelection (A : Pairs l p) (small : Fin p→Bool) where
  K : List (Fin (p+p))
  distinct : K.Nodup
  one : ∀ e,(if lowFirst K e then 1 else 0)+(if highFirst K e then 1 else 0)=
    (if small e then 1 else 0)
  balanced : ∀ x,
    floorWeight (A.smallDegree small x) 2≤(bucket K A.incidence.right x).length ∧
    (bucket K A.incidence.right x).length≤ceilWeight (A.smallDegree small x) 2

theorem choose_small (small : Fin p→Bool) : Nonempty (SmallSelection A small) := by
  obtain ⟨K,nd,left,right⟩ := A.incidence.round_weights (incidenceNumerator small) 2
    (by decide) (by
      intro e
      refine Fin.addCases (fun a => ?_) (fun a => ?_) e
      · simp only [incidenceNumerator,Fin.addCases_left]; split <;> omega
      · simp only [incidenceNumerator,Fin.addCases_right]; split <;> omega)
  refine ⟨⟨K,nd,?_,?_⟩⟩
  · intro e
    have range := left e
    rw [A.incidence_left_mass small e,A.incidence_left_count K nd e] at range
    cases h : small e
    · simp only [h,ite_false,reduceCtorEq] at range ⊢
      change 0≤_ ∧ _≤0 at range
      omega
    · simp only [h,ite_true] at range ⊢
      change 1≤_ ∧ _≤1 at range
      omega
  · intro x
    simpa only [A.incidence_right_mass small x] using right x

namespace SmallSelection
variable {A : Pairs l p} {small : Fin p→Bool} (S : SmallSelection A small)

theorem first_exactly_one (e : Fin p) (h : small e=true) :
    lowFirst S.K e=true ↔ highFirst S.K e=false := by
  have on := S.one e
  rw [h] at on
  cases x : lowFirst S.K e <;> cases y : highFirst S.K e <;> simp [x,y] at on ⊢

theorem no_non_small (e : Fin p) (h : small e=false) :
    lowFirst S.K e=false ∧ highFirst S.K e=false := by
  have on := S.one e
  rw [h] at on
  cases x : lowFirst S.K e <;> cases y : highFirst S.K e <;> simp [x,y] at on ⊢

/-- First and second first-kind counts differ by at most one. -/
theorem balance_error (x : Fin l) :
    let d := A.smallDegree small x
    let f := (bucket S.K A.incidence.right x).length
    2*f≤d+1 ∧ d≤2*f+1 := by
  dsimp only
  have check := S.balanced x
  let d := A.smallDegree small x
  have modEq := Nat.mod_add_div d 2
  have lim := Nat.mod_lt d (by decide : 0<2)
  change floorWeight d 2≤_ ∧ _≤ceilWeight d 2 at check
  unfold floorWeight ceilWeight at check
  by_cases rem : d%2=0 <;> simp [rem] at check <;> omega

end SmallSelection
end Pairs
end BHPT.SmallCore.SafePairs
