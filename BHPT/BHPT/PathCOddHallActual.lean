module
public import BHPT.PathCOddHallScalar

@[expose] public section

/-! Pre-C Hall construction: sample passing guests from the actual raw
vacancies, determine the required passing count from the already paid
parity ledger, charge repeated owner pairs, and obtain physical edges. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge BHPT.Coins BHPT.Nibble
variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

def oddPassingQuota (A : Exterior C b) (o : Fin (hostOrder b)) :=
  (A.residual.degree o-(OddActual.anchored A o).length)/2

theorem odd_sampled_payment
    (o : Fin (hostOrder b)) (raw : Fin m→Fin (hostOrder b)→Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (budget : BudgetB A) (room : (OddActual.anchored A o).length≤A.residual.degree o)
    (Z : List (Fin m)) (zd : Z.Nodup) (free : ∀ i∈Z,raw i o=true)
    (K extra : Nat) (p ε : Rat) (ε0 : 0<ε) (pOK : 0≤p ∧ p≤1)
    (card : Z.length≤hostOrder b) (many : hostOrder b+1≤(hostOrder b)^K)
    (large : rawCutoff K ε 2≤hostOrder b)
    (massLower : (oddPassingQuota A o:Rat)*(hostOrder b:Rat)⁻¹+ε≤
       p*(Z.length:Rat)*(hostOrder b:Rat)⁻¹)
    (massUpper : p*(Z.length:Rat)*(hostOrder b:Rat)⁻¹+ε≤
      ((oddPassingQuota A o+extra:Nat):Rat)*(hostOrder b:Rat)⁻¹)
    (lo q : Nat) (reverse : ∀ x,((lo+extra:Nat):Rat)*(hostOrder b:Rat)⁻¹+ε≤
      p*((Z.countP fun i => raw i x):Rat)*(hostOrder b:Rat)⁻¹)
    (w : Fin m→Rat) (δ ell upper cap ξ : Rat)
    (δ0 : 0<δ) (ell0 : 0≤ell) (upper0 : 0≤upper) (ξ0 : 0≤ξ) (cap0 : 0≤cap)
    (weight : ∀ i,δ≤w i)
    (degree : ∀ i,i∈OddActual.anchored A o ∨ i∈Z →
      q≤(OddRow.oddNeighbors A.residual o).countP (raw i) ∧
      ell*w i≤((OddRow.oddNeighbors A.residual o).countP (raw i):Rat))
    (pairs : ∀ i j,i≠j→
      ((OddRow.oddNeighbors A.residual o).countP (fun x => raw i x && raw j x):Rat)≤upper*w i*w j)
    (stock : ((OddRow.oddNeighbors A.residual o).length:Rat)≤cap)
    (reserve : 2*cap≤ξ*δ*(δ*((q+1:Nat):Rat)))
    (strict : ((A.residual.degree o-2*lo:Nat):Rat)*(upper+ξ)<ell*ell) :
    ∃ J : OddRow m, J.anchored=OddActual.anchored A o ∧ J.passing⊆Z ∧
      J.passing.length=oddPassingQuota A o ∧ Nonempty (J.OddReceipt A.residual o raw) := by
  obtain ⟨S,sd,sub,len,low⟩ := OddRow.sampled_guests Z zd (hostOrder b) K (oddPassingQuota A o)
    extra p ε ε0 pOK card many large raw massLower massUpper lo reverse
  let J := OddActual.rows A raw closed o S sd (fun i h => free i (sub h))
  have parity : LedgerParity A.residual (OddActual.allEnds A) := by
    intro x
    have e : OddActual.allEnds A=endpointsOf A (realAddresses C) := OddActual.all_ends_eq A
    rw [e]
    exact budget.parity x
  have e := OddActual.actual_quota A o A.residual parity room
  have quota : J.anchored.length+2*J.passing.length=A.residual.degree o := by
    change (OddActual.anchored A o).length+2*S.length=A.residual.degree o
    rw [len]
    exact e
  have total : J.roles.length=A.residual.degree o := J.roles_length.trans quota
  have reverse' x (_ : x∈OddRow.oddEdges A.residual o) :
      2*lo≤2*J.passing.countP (fun i => raw i (OddRow.other o x)) :=
    Nat.mul_le_mul_left _ (low _)
  have s0 : 2*lo≤J.roles.length := by
    have s := low o
    have hh := List.countP_le_length (l:=S) (p:=fun i => raw i o)
    have e := J.roles_length
    change J.roles.length=J.anchored.length+2*S.length at e
    omega
  refine ⟨J,rfl,sub,len,J.pay_from_raw_rows A.residual o raw w ell upper cap ell0 upper0 cap0
    (fun i => Rat.le_trans (Rat.le_of_lt δ0) (weight i)) q (2*lo) quota reverse' s0 ?_ pairs stock ?_⟩
  · rintro i (h|h)
    · exact degree i (.inl h)
    · exact degree i (.inr (sub h))
  · intro _ qual _ X eq _ _
    apply J.hall_scalar w δ ell upper cap ξ δ0 ξ0 weight q (2*lo) reserve
    · rw [total]
      exact strict
    · omega

end BHPT.PathCase.StageG
