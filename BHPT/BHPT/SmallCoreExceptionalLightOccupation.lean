module
public import BHPT.SmallCoreExceptionalLightDateStock
public import BHPT.SmallCoreExceptionalLightCompletedBudget

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def original_aux_bill {T : Tree} (J : Z.HeavyDatedJob T) (y : Fin (m+1+p)) : Nat :=
  mass J.originalAux (fun u=>if J.seed.image u=y then tipCount T u else 0)

private theorem one_invoice {α : Type} (w : α→Nat) (A : List α) (u : α) (um : u∈A) :
    w u≤mass A w := by
  obtain ⟨before,after,h⟩ := List.append_of_mem um
  rw [h,mass_append_exact]
  change w u≤mass before w+(w u+mass after w)
  omega

namespace HeavyDatedJob.LightChoice.Payment
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
    {Q W qBan wBan : List (Fin (m+1+p))}
    {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

/-- Any actually present head of this completed guest carries at
least one original K0-weight, either in the selected trace or in
the genuine immutable auxiliary invoice on the old map. -/
theorem occupied_count_paid (y : Fin (m+1+p)) (yq : y∈Q) (K0 : Nat)
    (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux) (off : ∀ x∈W,x∉Q)
    (min : ∀ u∈J.originalSelected++J.originalAux,K0≤tipCount T u) :
    (if y∈J.fullLive.map B.original.last.frame.image then K0 else 0)≤
      mass B.original.events (fun e=>if e.label=y then e.weight else 0)+original_aux_bill Z J y := by
  by_cases occ : y∈J.fullLive.map B.original.last.frame.image
  · rw [ite_eq_left occ]
    obtain ⟨u,um,eq⟩ := List.mem_map.mp occ
    have both := (B.creditAfter Z oldQ off).visible u um (eq.symm ▸ yq)
    have enough := min u both
    rcases List.mem_append.mp both with sel|aux
    · have price := one_invoice (fun a=>if B.original.last.frame.image a=y then tipCount T a else 0)
        J.originalSelected u sel
      rw [ite_eq_left eq] at price
      rw [B.head_read Z]
      unfold forestLoad mass
      rw [List.map_map]
      exact Nat.le_trans (Nat.le_trans enough price) (Nat.le_add_right _ _)
    · have located : J.seed.image u=y := (B.original.last.kept u (J.fixedAux aux)).symm.trans eq
      have price := one_invoice (fun a=>if J.seed.image a=y then tipCount T a else 0) J.originalAux u aux
      rw [ite_eq_left located] at price
      exact Nat.le_trans (Nat.le_trans enough price) (Nat.le_add_left _ _)
  · rw [ite_eq_right occ]
    exact Nat.zero_le _

end HeavyDatedJob.LightChoice.Payment

variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} (pairs : HeavyPairBook t (Fin (m+1+p)))

def completedOccup (row : Σ i,CompletedRow Z A cols Q W i) (y : Fin (m+1+p)) : Nat :=
  if y∈(jobs Z A cols row.1).fullLive.map row.2.placed.image then 1 else 0

theorem LightRun.occupied_toll {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (L : Z.LightRun (jobs Z A cols) Q W I S U)
    (y : Fin (m+1+p)) (yq : y∈Q) (K0 : Nat)
    (old : ∀ i,∀ u∈(jobs Z A cols i).old,(jobs Z A cols i).seed.image u∈Q→u∈(jobs Z A cols i).originalAux)
    (off : ∀ x∈W,x∉Q)
    (min : ∀ i∈I,∀ u∈(jobs Z A cols i).originalSelected++(jobs Z A cols i).originalAux,K0≤tipCount (trees i) u) :
    K0*mass (L.completedRows Z pairs) (fun row=>completedOccup Z row y)+
      mass S.paidMarks (LightMark.single y) ≤
    mass U.paidMarks (LightMark.single y)+mass I (fun i=>original_aux_bill Z (jobs Z A cols i) y) := by
  induction L with
  | done => simp [completedRows,mass]
  | @step i I S U qBan wBan C B rest ih =>
    have step := B.occupied_count_paid Z y yq K0 (old i) off (min i List.mem_cons_self)
    have p := ih (fun j h=>min j (List.mem_cons_of_mem _ h))
    rw [show (S.advance Z (jobs Z A cols) i B).paidMarks=
        S.paidMarks++B.original.events.map (LightMark.fromDate i) from rfl,mass_append_exact] at p
    have event := show mass (B.original.events.map (LightMark.fromDate i)) (LightMark.single y)=
        mass B.original.events (fun e=>if e.label=y then e.weight else 0) from by
      unfold mass
      rw [List.map_map]
      rfl
    rw [event] at p
    let row := CompletedRow.ofPostNative Z A (S.postNative Z (jobs Z A cols) pairs i B)
    let h₀ := completedOccup Z ⟨i,row⟩ y
    have occ : K0*h₀=(if y∈(jobs Z A cols i).fullLive.map B.original.last.frame.image then K0 else 0) := by
      unfold h₀ completedOccup
      change K0*(if y∈(jobs Z A cols i).fullLive.map B.original.last.frame.image then 1 else 0)=_
      split <;> simp
    rw [←occ] at step
    change K0*(h₀+mass (rest.completedRows Z pairs) (fun row=>completedOccup Z row y))+
      mass S.paidMarks (LightMark.single y)≤
        mass U.paidMarks (LightMark.single y)+(original_aux_bill Z (jobs Z A cols i) y+
          mass I (fun j=>original_aux_bill Z (jobs Z A cols j) y))
    rw [Nat.mul_add]
    omega

end BHPT.SmallCore.Regular.Layout
