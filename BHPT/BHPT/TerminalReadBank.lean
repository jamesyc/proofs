module
public import BHPT.TerminalFrozenOrigins
public import BHPT.AtomLightBatch

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

/-- A single honest Boolean report. A physical edge, allowed slot or
one realized parent position may depend on more than one source bit. -/
structure ReadBit (α : Type) where
  addresses : List α
  bit : (α→Bool)→Bool
  reads : ∀ ω σ, (∀ a∈addresses,ω a=σ a) → bit ω=bit σ

def ReadBit.coordinate (a : α) : ReadBit α where
  addresses := [a]
  bit ω := ω a
  reads _ _ same := same a (by simp)

def ReadBit.constant (b : Bool) : ReadBit α where
  addresses := []
  bit _ := b
  reads _ _ _ := rfl

/-- Exact signed coefficient times a conjunction, with range |c|. -/
def ReadBit.weightedProduct (T : List (ReadBit α)) (c : Rat) : RangedRead α where
  addresses := T.flatMap ReadBit.addresses
  eval ω := if T.all (fun t => t.bit ω) then c else 0
  reads := by
    intro ω σ e
    have E : T.all (fun t => t.bit ω)=T.all (fun t => t.bit σ) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact forall_congr' (fun t => forall_congr' (fun ht =>
        (t.reads ω σ (fun a ha => e a (List.mem_flatMap.mpr ⟨t,ht,ha⟩))) ▸ Iff.rfl))
    change (if T.all (fun t => t.bit ω) then c else 0) = (if T.all (fun t => t.bit σ) then c else 0)
    rw [E]
  width := if 0≤c then c else -c
  width_nonneg := by split <;> grind
  range := by intro ω σ; split <;> split <;> split <;> grind

end BHPT.Coins

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {α : Type} [DecidableEq α] {m v g : Nat}

structure TerminalReadBank (α : Type) (m v g : Nat) where
  physical : Fin v→Fin v→ReadBit α
  permission : Fin g→Fin v→ReadBit α
  parentAt : Fin m→Fin v→ReadBit α

/-- Measurability/observation interface for the actual exposure, not
an independence promise about the three report types. -/
structure TerminalReadBank.Realizes (B : TerminalReadBank α m v g)
    (ω : α→Bool) (P : TerminalRoster m v g) (R : Graph v) (allow : Fin g×Fin v→Bool) : Prop where
  physical : ∀ y z,(B.physical y z).bit ω=true ↔ R.Adj y z
  permission : ∀ i z,(B.permission i z).bit ω=allow (i,z)
  position : ∀ u y,(B.parentAt u y).bit ω=true ↔ P.image u=y

def TerminalReadBank.iTerms (B : TerminalReadBank α m v g) (A : FrozenOrigins m v g)
    (M : Rat) : IAddress m v g→List (RangedRead α)
  | .tail u y => (List.finRange v).map fun z =>
      ReadBit.weightedProduct [B.physical y z,B.permission (A.guest u) z] ((A.coeffs M).weight u y z)
  | .direction y z => (List.finRange m).map fun u =>
      ReadBit.weightedProduct [B.parentAt u y,B.permission (A.guest u) z] ((A.coeffs M).weight u y z)
  | .slot i z => ((List.finRange m).filter fun u => decide (A.guest u=i)).flatMap fun u =>
      (List.finRange v).map fun y => ReadBit.weightedProduct
        [B.parentAt u y,B.physical z y] ((A.coeffs M).weight u y z)

/-- Boolean products for all three lower-stock rows, including the
diagonal paired-mask case. A duplicate address is not introduced as
a fresh coin. -/
inductive JAddress (v g : Nat)
  | legal (y x z : Fin v)
  | masks (y : Fin v) (i j : Fin g)
  | paths (y x : Fin v)

def TerminalReadBank.jTerms (B : TerminalReadBank α m v g) (guest : Fin m→Fin g) :
    JAddress v g→List (RangedRead α)
  | .legal y x z => (List.finRange m).map fun u =>
      ReadBit.weightedProduct [B.parentAt u y,B.permission (guest u) x,B.permission (guest u) z] 1
  | .masks y i j => (List.finRange v).map fun z =>
      ReadBit.weightedProduct [B.physical y z,B.permission i z,B.permission j z] 1
  | .paths y x => (List.finRange v).map fun z =>
      ReadBit.weightedProduct [B.physical y z,B.physical x z] 1

def jAddresses (v g : Nat) : List (JAddress v g) :=
  ((List.finRange v).flatMap fun y => (List.finRange v).flatMap fun x =>
    (List.finRange v).map (JAddress.legal y x)) ++
  (((List.finRange v).flatMap fun y => (List.finRange g).flatMap fun i =>
      (List.finRange g).map (JAddress.masks y i)) ++
   ((List.finRange v).flatMap fun y => (List.finRange v).map (JAddress.paths y)))

theorem jAddresses_mem (q : JAddress v g) : q∈jAddresses v g := by
  cases q with
  | legal y x z =>
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨y,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩⟩)
  | masks y i j =>
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨y,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩⟩))
  | paths y x =>
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩))

theorem atLabel_sum (P : TerminalRoster m v g) (u : Fin m) (F : Fin v→Rat) :
    ((List.finRange v).map (fun t => if P.image u=t then F t else 0)).sum=F (P.image u) := by
  classical
  have mapFilter :
      (((List.finRange v).filter (fun t => decide (P.image u=t))).map F).sum =
        ((List.finRange v).map (fun t => if P.image u=t then F t else 0)).sum := by
    simpa only [decide_eq_true_eq] using (sum_filter_as_ite (List.finRange v) (fun t => decide (P.image u=t)) F)
  rw [←mapFilter]
  have e : ((List.finRange v).filter (fun t => decide (P.image u=t))).Perm [P.image u] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro t
    simp [Eq.comm]
  rw [rat_sum_perm e F]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

private theorem sum_flatmap_reads (L : List β) (f : β→List γ) (u : γ→Rat) :
    ((L.flatMap f).map u).sum=(L.map (fun a => ((f a).map u).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem TerminalReadBank.observes_i (B : TerminalReadBank α m v g) (ω : α→Bool)
    (A : FrozenOrigins m v g) (M : Rat) (P : TerminalRoster m v g)
    (R : Graph v) (allow : Fin g×Fin v→Bool) (good : B.Realizes ω P R allow)
    (same : P.guest=A.guest) (t : IAddress m v g) :
    scoreOf (B.iTerms A M t) ω=A.observedTest M P R allow t := by
  classical
  cases t with
  | tail u y =>
    unfold TerminalReadBank.iTerms FrozenOrigins.observedTest FrozenTerminalCoefficients.tailObs tailIndex
    simp only [scoreOf,List.map_map]
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    simp only [Function.comp_def]
    apply List.map_congr_left
    intro z _
    simp only [ReadBit.weightedProduct,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true_iff,good.physical,good.permission,←same,decide_eq_true_eq]
  | direction y z =>
    unfold TerminalReadBank.iTerms FrozenOrigins.observedTest FrozenTerminalCoefficients.dirObs TerminalRoster.directionIndex
    simp only [scoreOf,List.map_map]
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    simp only [Function.comp_def]
    apply List.map_congr_left
    intro u _
    simp only [ReadBit.weightedProduct,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true_iff,good.position,good.permission,←same,decide_eq_true_eq]
  | slot i z =>
    unfold TerminalReadBank.iTerms FrozenOrigins.observedTest FrozenTerminalCoefficients.slotObs TerminalRoster.slotIndex
    simp only [scoreOf,sum_flatmap_reads]
    rw [sum_filter_as_ite,sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    simp only [←same,List.map_map,Function.comp_def,ReadBit.weightedProduct,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true_iff,good.position,good.physical,decide_eq_true_eq]
    calc
      (if P.guest u=i then ((List.finRange v).map fun y =>
        if P.image u=y ∧ R.Adj z y then (A.coeffs M).weight u y z else 0).sum else 0)
        = if P.guest u=i then ((List.finRange v).map fun y =>
          if P.image u=y then (if R.Adj z y then (A.coeffs M).weight u y z else 0) else 0).sum else 0 := by
            split <;> try rfl
            apply congrArg List.sum
            apply List.map_congr_left
            intro y _
            by_cases a : P.image u=y <;> simp [a]
      _ = _ := by rw [atLabel_sum]; by_cases uI : P.guest u=i <;> simp [uI]

end BHPT.TerminalMoments
