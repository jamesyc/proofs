module
public import BHPT.PathChestOriginalReceipt

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

variable {m : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}

structure MenuE (J : FProgram (hostOrder b) g n) (L : SideLayout b)
    (G : Graph (hostOrder b)) (S : List (Fin j × Fin b)) : Prop where
  orient : ∃ (side : Fin (hostOrder b) → Bool) (D reserve freeCap forcedCap rounds : Nat),
    (∀ x, side (L.left.toFun x) = false) ∧ (∀ x, side (L.right.toFun x) = true) ∧
    J.CorrectionStock G side (L.pendingPairs S) D reserve freeCap forcedCap rounds
  active : ∀ e ∈ G.edges, e.low ≠ L.special ∧ e.high ≠ L.special
  noMate : ∀ x, L.arc (x,x) ∉ G.edges
  unique : S.Nodup
  stock : G.edges.length = 3*S.length + 11*n

/-- No future route hypotheses. The earlier ledger, the eligible
E menus and the pre-F tests suffice for the original tree packing. -/
theorem paid_from_E (K : EFrame J L S M G A) (menu : MenuE J L G S)
    (large : cutoff t ≤ b) (few : permitted b g t)
    (pre : Prepared t L G S M r W N) : Nonempty (PaidCrops A) := by
  obtain ⟨side,D,reserve,free,forced,rounds,sl,sr,tape⟩ := menu.orient
  obtain ⟨q,⟨R⟩⟩ := finish_E J large few pre side sl sr D reserve free forced rounds tape
    menu.active menu.noMate menu.unique menu.stock
  exact ⟨K.assemble q R⟩

theorem packing_from_E (K : EFrame J L S M G A) (menu : MenuE J L G S)
    (large : cutoff t ≤ b) (few : permitted b g t)
    (pre : Prepared t L G S M r W N) : Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_E K menu large few pre
  exact paid.finish

variable {d u v w : Nat}

structure Readout (L : SideLayout b) (G : Graph (hostOrder b)) (S : List (Fin j × Fin b))
    (M : Fin j → List (Fin (hostOrder b))) (r d t : Nat) : Prop where
  rows : rowSize S r
  tests : Probed L G S M (slotRate b r (d+2*r) (hostOrder b)) (tolerance b t)
  guest : Census L S M (slotRate b r (d+2*r) (hostOrder b)) (tolerance b t)

theorem native_paid (K : EFrame J L S M G A) (menu : MenuE J L G S)
    (stocks : Native b j r g d u v w) (large : launch u v w ≤ b)
    (measured : Readout L G S M r d (scaleFor u v w)) : Nonempty (PaidCrops A) :=
  paid_from_E K menu (runway large).2.2.1 (stocks.spare large)
    (stocks.prepared large measured.rows measured.tests measured.guest)

theorem native_packing (K : EFrame J L S M G A) (menu : MenuE J L G S)
    (stocks : Native b j r g d u v w) (large : launch u v w ≤ b)
    (measured : Readout L G S M r d (scaleFor u v w)) : Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := native_paid K menu stocks large measured
  exact paid.finish

end BHPT.PathCase.StageG
