module
public import BHPT.PathCaseSidePatterns
public import BHPT.PathCaseParity

@[expose] public section

/-! The exact Stage-F update in the actual graph. Signed correction
at a host is computed from physical incidence and outstanding
requests, not from a surrogate density. -/

namespace BHPT.PathCase
variable {v : Nat}

def signedEndpoints (s : Fin v → Bool) (x a b : Fin v) : Int :=
  if x=a ∨ x=b then (if s a=s b then 1 else -1) else 0

def signedStock (s : Fin v → Bool) (x : Fin v) (E : List (Edge v)) : Int :=
  (E.map fun e => signedEndpoints s x e.low e.high).sum

def signedJobs (s : Fin v → Bool) (x : Fin v) (P : List (Fin v × Fin v)) : Int :=
  (P.map fun p => signedEndpoints s x p.1 p.2).sum

def FDiscrepancy (s : Fin v → Bool) (H : Graph v)
    (pending3 pending11 : List (Fin v × Fin v)) (x : Fin v) : Int :=
  signedStock s x H.edges - (endIncidence x pending3:Int) + signedJobs s x pending11

private theorem int_sum_perm {A B : List α} (p : A.Perm B) (f : α → Int) :
    (A.map f).sum = (B.map f).sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]
  | swap a b X => simp [Int.add_left_comm]
  | trans p q e f => exact e.trans f

theorem signedEndpoints_comm (s : Fin v → Bool) (x a b : Fin v) :
    signedEndpoints s x a b = signedEndpoints s x b a := by
  simp only [signedEndpoints, or_comm (a := x=a), eq_comm (a := s a)]

private theorem side_equal_flip (f a b : Bool) : (a != f) = (b != f) ↔ a=b := by
  cases f <;> cases a <;> cases b <;> decide

private theorem bool_cross (a b : Bool) : (a != b) = true ↔ a≠b := by
  cases a <;> cases b <;> decide

theorem run_signedStock (s : Fin v → Bool) {H : Graph v} (R : Run H 11)
    (p : FPattern) (swap : Bool)
    (sides : ∀ i, s (R.site i) = (p.side i != swap)) (i : Fin 12) :
    signedStock s (R.site i) R.edges = p.charge i := by
  unfold signedStock Run.edges FPattern.charge
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  change signedEndpoints s (R.site i) (R.edge k).low (R.edge k).high = _
  have same : (s (R.site k.castSucc) = s (R.site k.succ)) ↔
      p.side k.castSucc = p.side k.succ := by rw [sides,sides,side_equal_flip]
  have a : (R.site i = R.site k.castSucc) ↔ i=k.castSucc := ⟨R.inj,congrArg R.site⟩
  have b : (R.site i = R.site k.succ) ↔ i=k.succ := ⟨R.inj,congrArg R.site⟩
  have e : signedEndpoints s (R.site i) (R.site k.castSucc) (R.site k.succ) =
      (if i=k.castSucc ∨ i=k.succ then if p.isCross k then -1 else 1 else 0) := by
    simp only [signedEndpoints,a,b,same,FPattern.isCross,bool_cross]
    by_cases z : p.side k.castSucc = p.side k.succ <;> simp [z]
  rcases R.edge_ends k with h | h
  · rw [h.1,h.2,e]
  · rw [h.1,h.2,signedEndpoints_comm,e]

theorem run_signedStock_outside (s : Fin v → Bool) {H : Graph v} (R : Run H k)
    (x : Fin v) (away : ∀ i, x≠R.site i) : signedStock s x R.edges = 0 := by
  unfold signedStock Run.edges
  rw [List.map_map]
  have e : ((List.finRange k).map ((fun e => signedEndpoints s x e.low e.high) ∘ R.edge)) =
      (List.finRange k).map (fun _ => (0:Int)) := by
    apply List.map_congr_left
    intro i _
    rcases R.edge_ends i with h | h <;>
      simp [h.1,h.2,signedEndpoints,away]
  rw [e]
  have h (W : List (Fin k)) : (W.map (fun _ => (0:Int))).sum = 0 := by
    induction W with
    | nil => rfl
    | cons a W ih => simp only [List.map_cons,List.sum_cons,ih,Int.add_zero]
  exact h _

theorem end_job_signed (s : Fin v → Bool) {H : Graph v} (R : Run H 11)
    (p : FPattern) (swap : Bool)
    (sides : ∀ i, s (R.site i) = (p.side i != swap)) (i : Fin 12) :
    signedEndpoints s (R.site i) (R.site 0) (R.site (Fin.last 11)) = p.requestCharge i := by
  have a : (R.site i = R.site 0) ↔ i=0 := ⟨R.inj,congrArg R.site⟩
  have b : (R.site i = R.site (Fin.last 11)) ↔ i=11 := ⟨R.inj,congrArg R.site⟩
  have c : (s (R.site 0) = s (R.site (Fin.last 11))) ↔ p.side 0 = p.side 11 := by
    rw [sides,sides,side_equal_flip]
    rfl
  simp only [signedEndpoints,FPattern.requestCharge,FPattern.requestSign,a,b,c]

/-- At every actual label of the installed path, subtract exactly the
prescribed signed correction (endpoints included). -/
theorem payF_on_site (s : Fin v → Bool) {H H' : Graph v} (R : Run H 11)
    (pending3 pending11 : List (Fin v × Fin v)) (p : FPattern) (swap : Bool)
    (sides : ∀ i, s (R.site i) = (p.side i != swap))
    (stock : H.edges.Perm (H'.edges ++ R.edges)) (i : Fin 12) :
    FDiscrepancy s H' pending3 pending11 (R.site i) =
      FDiscrepancy s H pending3 ((R.site 0,R.site (Fin.last 11))::pending11) (R.site i) -
        p.correction i := by
  let x := R.site i
  have eq := int_sum_perm stock (fun e => signedEndpoints s x e.low e.high)
  rw [List.map_append,List.sum_append] at eq
  change signedStock s x H.edges = signedStock s x H'.edges+signedStock s x R.edges at eq
  have g := run_signedStock s R p swap sides i
  have f := end_job_signed s R p swap sides i
  have c := p.exact_charge i
  simp only [FDiscrepancy,signedJobs,List.map_cons,List.sum_cons]
  change signedStock s x H'.edges - (endIncidence x pending3:Int) + signedJobs s x pending11 =
    signedStock s x H.edges - (endIncidence x pending3:Int) +
      (signedEndpoints s x (R.site 0) (R.site (Fin.last 11))+signedJobs s x pending11) -
      p.correction i
  change signedStock s x R.edges = p.charge i at g
  change signedEndpoints s x (R.site 0) (R.site (Fin.last 11)) = p.requestCharge i at f
  omega

theorem payF_off_site (s : Fin v → Bool) {H H' : Graph v} (R : Run H 11)
    (pending3 pending11 : List (Fin v × Fin v)) (x : Fin v) (away : ∀ i, x≠R.site i)
    (stock : H.edges.Perm (H'.edges ++ R.edges)) :
    FDiscrepancy s H' pending3 pending11 x =
      FDiscrepancy s H pending3 ((R.site 0,R.site (Fin.last 11))::pending11) x := by
  have eq := int_sum_perm stock (fun e => signedEndpoints s x e.low e.high)
  rw [List.map_append,List.sum_append] at eq
  change signedStock s x H.edges = signedStock s x H'.edges+signedStock s x R.edges at eq
  rw [run_signedStock_outside s R x away,Int.add_zero] at eq
  simp only [FDiscrepancy,signedJobs,List.map_cons,List.sum_cons]
  have hh : signedEndpoints s x (R.site 0) (R.site (Fin.last 11)) = 0 := by
    simp [signedEndpoints,away]
  rw [hh,Int.zero_add,eq]

end BHPT.PathCase
