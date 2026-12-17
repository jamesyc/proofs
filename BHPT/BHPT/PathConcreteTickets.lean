module
public import BHPT.PathConcreteChronology
public import BHPT.PathCaseAPairStageBHook

@[expose] public section
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary PathCase StageG CPanel Decomp PinMerge

def preparedBoardTicketCutoff (K d : Nat) (amp floor μ κ ε role : Rat)
    (amp0 : 0≤amp) (floor0 : 0<floor) (μ0 : 0<μ) (κ1 : 1≤κ) (ε0 : 0<ε) : Nat :=
  let L := bulkPointConstant K (amp^K) floor
  let L0 : 0≤L := Rat.mul_nonneg (Rat.pow_nonneg amp0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos floor0)))
  let extra := fun z J=>stageBTailCut J (queryNumerator K z role L μ)
  meteredChronologyCutoff K d L μ κ L μ ε extra κ1 L0 μ0 ε0

theorem prepared_board_all_tickets_at (K c C h d : Nat) (amp floor μ κ ε role : Rat)
    (amp0 : 0≤amp) (floor0 : 0<floor) (μ0 : 0<μ) (κ1 : 1≤κ) (ε0 : 0<ε) (role0 : 0≤role) :
    ∀ {b g w l : Nat},preparedBoardTicketCutoff K d amp floor μ κ ε role amp0 floor0 μ0 κ1 ε0≤hostOrder b →
    ∀ {F : Family g} {W : Batch F}
      (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
      (plans : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (plans i))
      (_I : S.D.Installed (hostOrder b))
      {R : (S.trim plans high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
      (clean : R.clean (S.flagged plans high ok))
      (_amp : B.amp=amp) (_floor : B.floor=floor) (_min : B.μ=μ)
      (_roles : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role)
      {n bb t : Nat} {keep : NativePort (hostOrder b) g→Bool}
      (_bits : ∀ a,(B.status a).protectedBit= !(keep a))
      (tests : List (BulkWatch B.job)),
    let M := S.pathChanges plans high ok clean B
    ∀ (view : B.Built M keep tests ε→Exterior plans b),
    (_read : ∀ (Q : B.Built M keep tests ε) (a : Tip plans),(view Q).image (site plans a).1 (site plans a).2 =
      (Q.paid.pick (S.locator plans high ok a).1).atFree (S.actualSortedTip plans high ok R a)) →
    B.Ready M C h n d bb t κ ε tests →
    (∀ i y,B.occupation M i y≤1) → (∀ e,B.wholeAt M e≤1) →
    (∀ a,(B.cell a).Loose (M a)) → (g≤hostOrder b ∨ (tickets plans).length≤(hostOrder b)^2) →
    ∃ Q : B.Built M keep tests ε,∀ x y,x≠y→
      (tickets plans).countP (actualPairHit (view Q) x y)
        ≤fourthUp (hostOrder b)+11 := by
  let L := bulkPointConstant K (amp^K) floor
  have L0 : 0≤L := Rat.mul_nonneg (Rat.pow_nonneg amp0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos floor0)))
  have D0 : 0≤L/μ := Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
  let extra := fun z J=>stageBTailCut J (queryNumerator K z role L μ)
  let P := meteredSchedule K κ L μ ε κ1 L0 μ0 ε0
  have pay := metered_chronology_with_extra_at K d L μ κ L μ ε extra D0 κ1 L0 μ0 ε0
  intro b g w l hN F W S J₀ plans high ok I R B clean ampEq floorEq μEq roles n bb t keep bits tests M view read ready slots physical loose available
  let U := B.policyAt M false
  let V := B.policyAt M true
  obtain ⟨stocks,⟨reserve⟩⟩ := B.paired_stock M tests ready slots physical
  have ordinary : BulkPressures (U.live B.status B.tape) (U.val B.status B.tape) K t L μ := by
    simpa only [ampEq,floorEq,μEq] using stocks
  have Rsv : BulkReserve (U.live B.status B.tape) (V.live B.status B.tape) K L μ := by
    simpa only [ampEq,floorEq,μEq] using reserve
  obtain ⟨room,large,go⟩ := pay (hostOrder b) hN
  obtain ⟨cert,width,bill,⟨A,same⟩⟩ := go ready.cap ordinary tests ready.meter ready.many
  obtain ⟨cap0,linear,square,one,two,total⟩ := bill
  exact S.pay_and_scatter_all_tickets plans high ok I B clean P tests A same
    (fun e=>same.symm ▸ normalized_atom_weight_nonneg _ _ ordinary.nonnegative ordinary.pos e)
    ready.own bits view read ready.main loose cert κ1 width ready.meter total Rsv L0 μ0 ready.pos ordinary.rank
    available cap0 linear square one two role role0 roles room large

open BulkBoard

def preparedScopedTicketCutoff (K d : Nat) (amp floor μ κ ε : Rat)
    (amp0 : 0≤amp) (floor0 : 0<floor) (μ0 : 0<μ) (κ1 : 1≤κ) (ε0 : 0<ε) : Nat :=
  preparedBoardTicketCutoff K d amp floor μ κ ε (fixedRoleCap amp floor μ) amp0 floor0 μ0 κ1 ε0

theorem prepared_native_scoped_all_tickets_at (K c C h d : Nat) (amp floor μ κ ε : Rat)
    (amp0 : 0≤amp) (floor0 : 0<floor) (μ0 : 0<μ) (κ1 : 1≤κ) (ε0 : 0<ε) :
    ∀ {b g w l : Nat},preparedScopedTicketCutoff K d amp floor μ κ ε amp0 floor0 μ0 κ1 ε0≤hostOrder b →
    ∀ {F : Family g} {W : Batch F}
      (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
      (plans : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (plans i))
      (I : S.D.Installed (hostOrder b))
      {R : (S.trim plans high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
      (clean : R.clean (S.flagged plans high ok))
      (_amp : B.amp=amp) (_floor : B.floor=floor) (_min : B.μ=μ)
      {n bb t : Nat} {keep : NativePort (hostOrder b) g→Bool}
      (_bits : ∀ a,(B.status a).protectedBit= !(keep a))
      (tests : List (BulkWatch B.job)),
    let M := S.pathChanges plans high ok clean B
    B.Ready M C h n d bb t κ ε tests →
    ∀ {limit : Fin g→Nat}, (S.trim plans high ok).body.Costed w (hostOrder b) limit →
    (∀ i y,B.occupation M i y≤1) →
    (∀ f,B.wholeAt M f≤1) →
    (_fit : Fits b W.family) →
    ∀ scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
      (R.table I.label I.slotOK I.edgeOK),
    ∃ Q : B.Built M keep tests ε,∀ x y,x≠y→
      (tickets plans).countP (actualPairHit (S.exterior_from_scoped plans high ok I B M scope Q) x y)
        ≤fourthUp (hostOrder b)+11 := by
  let role := fixedRoleCap amp floor μ
  intro b g w l hN F W S J₀ plans high ok I R B clean ae fe me n bb t keep bits tests M ready limit
    cost slots edges fit scope
  have go := prepared_board_all_tickets_at K c C h d amp floor μ κ ε role
    amp0 floor0 μ0 κ1 ε0 (fixedRoleCap_nonneg amp floor μ amp0 floor0 μ0)
    (b:=b) (g:=g) (w:=w) (l:=l)
  have loose : ∀ a,(B.cell a).Loose (M a) := S.pathChanges_loose plans high ok clean B
  have bound := B.fixedRoleCap_pays
  have roles : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role := by
    simpa only [role,ae,fe,me] using bound
  clear cost
  exact go hN S plans high ok I B clean ae fe me roles bits tests
    (S.exterior_from_scoped plans high ok I B M scope)
    (S.exterior_from_scoped_endpoint plans high ok I B M scope)
    ready slots edges loose (.inr (actual_ticket_budget plans fit))

end BHPT.AtomPrep.Parity.Program
