module
public import BHPT.SolMarkedDriftLower
public import BHPT.SolMarkedNativeMean
public import BHPT.SolMarkedRowBudget

@[expose] public section

/-! Original marked pin parents, before the protection bits or the
ordered pin injection are drawn. A row is indexed by a literal hub,
so a guest with several hubs retains all of its true coefficients. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c)

noncomputable def registeredMarkPin (y z : Fin v) : ProtectedBulkColumn v g c :=
  let W := J.markedPinPrice O (fun _=>false) z
  let C := W.column O.order O.unique D₀ degree tag y
  { column := C
    mark := fun i => guestSlotPort (A.hub.get i).guest z
    fan := by
      intro x
      let L := (List.finRange C.count).filter fun i=>decide (x=guestSlotPort (A.hub.get i).guest z)
      change L.length≤C.arity
      by_cases empty : L=[]
      · simp [empty]
      · have nonempty : 0<L.length := Nat.pos_of_ne_zero (fun d => empty (List.eq_nil_of_length_eq_zero d))
        let j := L[0]'nonempty
        have jmem : j∈L := List.getElem_mem ..
        have eqj := of_decide_eq_true (List.mem_filter.mp jmem).2
        have cut := C.coverage L ((List.nodup_finRange _).filter _) [C.key j] (by
          intro i im
          have eqi := of_decide_eq_true (List.mem_filter.mp im).2
          have eq := congrArg literalPort (eqi.symm.trans eqj)
          rw [guest_slot_literal,guest_slot_literal] at eq
          have h := congrArg Prod.fst (Sum.inr.inj eq)
          change (.inr (A.hub.get i).guest : Name v g)∈[.inr (A.hub.get j).guest]
          exact List.mem_singleton.mpr (congrArg Sum.inr h))
        rw [List.length_singleton,Nat.mul_one] at cut
        exact cut }

noncomputable def registeredMarkPinSheet : List (ExtraTapeRows v g c) :=
  (List.finRange v).flatMap fun y => ((List.finRange v).filter fun z=>decide (z≠y)).map fun z =>
    (J.registeredMarkPin O D₀ degree tag y z).tapeRows

theorem registered_mark_pin_mem {y z : Fin v} (away : z≠y) :
    (J.registeredMarkPin O D₀ degree tag y z).tapeRows∈J.registeredMarkPinSheet O D₀ degree tag :=
  List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map_of_mem
    (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true away⟩)⟩

theorem registered_mark_pin_count : (J.registeredMarkPinSheet O D₀ degree tag).length≤v*v := by
  apply Nat.le_trans (flatMap_length_bound _ _ v (fun y _ => ?_))
  · simp only [List.length_finRange,Nat.le_refl]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_finRange,Nat.le_refl])

theorem registered_mark_pin_eligible (G : Nat) (guests : g≤2*v) (fit : 2*(D₀+1)≤G)
    (y z : Fin v) :
    (J.registeredMarkPin O D₀ degree tag y z).column.Calibrated G := by
  apply (J.markedPinPrice O (fun _=>false) z).calibrated O.order O.unique D₀ degree tag y G guests
  change ((2*(D₀+1):Nat):Rat)*1≤(G:Rat)
  rw [Rat.mul_one]
  exact Rat.natCast_le_natCast.mpr fit

end BHPT.AtomPrep.AtomDecomposition.TipBook
