module
public import BHPT.PathChestRoutingRows

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

def initialRow (J : FProgram v g t) (G : Graph v) (side : Fin v → Bool)
    (P3 : List (Fin v × Fin v)) (x : Fin v) :=
  (FProgram.Prefix.initial (J:=J) (G:=G)).discrepancy side P3 x

def requestsOf (J : FProgram v g t) := (List.finRange t).map J.ends

theorem initialRow_eq (J : FProgram v g t) (G : Graph v) (side : Fin v → Bool)
    (P3 : List (Fin v × Fin v)) (x : Fin v) :
    initialRow J G side P3 x = FDiscrepancy side G P3 (requestsOf J) x := by
  have init {α : Type} (L : List α) [DecidableEq α] : Hall.without L [] = L := by simp [Hall.without]
  simp only [initialRow,FProgram.Prefix.discrepancy,FProgram.Prefix.current,
    FProgram.Prefix.paidEdges,FRoute.usage,FProgram.Prefix.initial,
    FProgram.Prefix.remainderJobs,FProgram.Prefix.left,List.map_nil,List.flatMap_nil,
    requestsOf,GraphRemainder,FDiscrepancy,init]

theorem routingDebt {d : Fin v → Int} (cap : ∀ x, (d x).natAbs ≤ 4*m) :
    correctionDebt d ≤ 4*(v*m) := by
  have s (A : List (Fin v)) : (A.map fun x => (d x).natAbs).sum ≤ 4*m*A.length := by
    induction A with
    | nil => simp
    | cons a A ih =>
      have p := cap a
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  exact Nat.le_trans (s (List.finRange v)) (by
    rw [List.length_finRange];exact Nat.le_of_eq (by ac_rfl))

/-- Witnesses visible before the first routing action. The center
o can be excluded explicitly; no nonzero claim is made at o. -/
structure ForecastF (J : FProgram v g t) (G : Graph v) (side : Fin v → Bool)
    (P3 : List (Fin v × Fin v)) (o : Fin v) (h l m : Nat) : Prop where
  quota : ∀ a, (jobsOf J a).length ≤ g
  lower : ∀ a, g ≤ 2*(jobsOf J a).length
  admissible : ∀ i x, J.visible i x → x≠o
  menus : ∀ a c (Y : List (Fin v)), Y.Nodup → Y.length≤2 → o∉Y →
    4*(v/h) ≤ (PathMenu.eligible G (J.staticGate side a c) (0:Fin 12) Y).length
  slots : ∀ x y, x≠y → x≠o → y≠o → g ≤ l*(goodRows J x y).length
  center : initialRow J G side P3 o = 0
  even : ∀ x, initialRow J G side P3 x % 2=0
  balanced : ∀ z, sideSum side (initialRow J G side P3) z=0
  close : ∀ x, (initialRow J G side P3 x).natAbs ≤ 4*m

end BHPT.PathCase.StageG
