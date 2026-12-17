module
public import BHPT.PathCaseFCorrCount

@[expose] public section

/-! Actual correction ledger invariant. Opposite-site availability
is a consequence of measured prelists and the true caps, not a
hypothesis of the chronological transition. -/

namespace BHPT.PathCase.FProgram
open SmallCore
variable {v g t : Nat} {G : Graph v} (J : FProgram v g t)

/-- Stage E supplies just constant-form menu and initial row
inequalities. All losses along the F correction loop are derived
from these numerical premises. -/
structure CorrectionStock (G : Graph v) (side : Fin v→Bool) (P3 : List (Fin v×Fin v))
    (C reserve freeCap forcedCap rounds : Nat) : Prop where
  menus : J.MenuStock G side C reserve
  initial_even : ∀ x,(Prefix.initial (J:=J) (G:=G)).discrepancy side P3 x % 2=0
  initial_balanced : ∀ z,sideSum side ((Prefix.initial (J:=J) (G:=G)).discrepancy side P3) z=0
  initial_fixed_cap : ∀ x,((Prefix.initial (J:=J) (G:=G)).discrepancy side P3 x).natAbs≤2*forcedCap
  rounds_cap : correctionDebt ((Prefix.initial (J:=J) (G:=G)).discrepancy side P3)≤4*rounds
  saturation : 12*rounds < (reserve+1)*freeCap
  requests : ∀ u w, u≠w →
    (Prefix.initial (J:=J) (G:=G)).discrepancy side P3 u ≠ 0 →
    (Prefix.initial (J:=J) (G:=G)).discrepancy side P3 w ≠ 0 →
    rounds+(2*(freeCap+forcedCap))*C <
      ((List.finRange t).filter fun i => J.free (J.guest i) u && J.free (J.guest i) w).length

structure CorrectionState (G : Graph v) (side : Fin v→Bool) (P3 : List (Fin v×Fin v))
    (freeCap : Nat) where
  ledger : J.Prefix G
  marks : List (Fin v×Fin v)
  covered : ∀ x,Prefix.forcedUses marks x≤ledger.newUses x
  free_bound : ∀ x,ledger.freeUses marks x≤freeCap
  fixed_exact : ∀ x,(ledger.discrepancy side P3 x).natAbs+2*Prefix.forcedUses marks x =
    ((Prefix.initial (J:=J) (G:=G)).discrepancy side P3 x).natAbs
  count_exact : correctionDebt (ledger.discrepancy side P3)+4*ledger.paid.length =
    correctionDebt ((Prefix.initial (J:=J) (G:=G)).discrepancy side P3)
  balanced : ∀ z,sideSum side (ledger.discrepancy side P3) z=0
  even : ∀ x,ledger.discrepancy side P3 x%2=0

namespace CorrectionState
variable {J}
variable {side : Fin v→Bool} {P3 : List (Fin v×Fin v)}
variable {C reserve freeCap forcedCap rounds : Nat}

def start (h : J.CorrectionStock G side P3 C reserve freeCap forcedCap rounds) :
    J.CorrectionState G side P3 freeCap where
  ledger := Prefix.initial
  marks := []
  covered := by intro x; simp [Prefix.forcedUses,endIncidence]
  free_bound := by intro x; simp [Prefix.freeUses,Prefix.newUses,Prefix.initial]
  fixed_exact := by intro x; simp [Prefix.forcedUses,endIncidence]
  count_exact := by simp [Prefix.initial]
  balanced := h.initial_balanced
  even := h.initial_even

theorem paid_bound (S : J.CorrectionState G side P3 freeCap)
    (h : J.CorrectionStock G side P3 C reserve freeCap forcedCap rounds) :
    S.ledger.paid.length≤rounds := by
  have p := S.count_exact
  have z := h.rounds_cap
  omega

theorem use_bound (S : J.CorrectionState G side P3 freeCap)
    (h : J.CorrectionStock G side P3 C reserve freeCap forcedCap rounds) (x : Fin v) :
    S.ledger.newUses x≤freeCap+forcedCap := by
  have c := S.covered x
  have f := S.free_bound x
  have q := S.fixed_exact x
  have b := h.initial_fixed_cap x
  unfold Prefix.freeUses at f
  omega

theorem choose_clean (S : J.CorrectionState G side P3 freeCap)
    (h : J.CorrectionStock G side P3 C reserve freeCap forcedCap rounds) (u w : Fin v) (ne : u≠w)
    (u0 : S.ledger.discrepancy side P3 u ≠ 0)
    (w0 : S.ledger.discrepancy side P3 w ≠ 0) :
    ∃ i∈S.ledger.left,
      J.free (J.guest i) u=true ∧ J.free (J.guest i) w=true ∧
      u∉S.ledger.banned (J.guest i) ∧ w∉S.ledger.banned (J.guest i) := by
  let P := S.ledger
  let blocked := P.blocked u w
  have d : blocked.length≤2*(freeCap+forcedCap) := by
    have e := P.blocked_size u w
    have f := S.use_bound h u
    have j := S.use_bound h w
    change P.newUses u≤freeCap+forcedCap at f
    change P.newUses w≤freeCap+forcedCap at j
    change blocked.length≤P.newUses u+P.newUses w at e
    omega
  have enough : (P.paid.map Entry.id).length+blocked.length*C <
      ((List.finRange t).filter fun i => J.free (J.guest i) u && J.free (J.guest i) w).length := by
    rw [List.length_map]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (S.paid_bound h) (Nat.mul_le_mul_right _ d)) (h.requests u w ne
        (by have p := S.fixed_exact u; omega)
        (by have p := S.fixed_exact w; omega))
  obtain ⟨i,hi,fit,nb⟩ := FSelection.choose_request (List.finRange t) P.left (P.paid.map Entry.id)
    (List.nodup_finRange _) P.requestStock.symm J.guest (fun i => J.free (J.guest i) u && J.free (J.guest i) w)
    blocked C h.menus.quotas enough
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp fit
  have q := P.not_in_guest_ban u w (J.guest i) nb a b
  exact ⟨i,hi,a,b,q.1,q.2⟩

end CorrectionState
end BHPT.PathCase.FProgram
