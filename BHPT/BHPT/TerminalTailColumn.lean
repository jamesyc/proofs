module
public import BHPT.AtomBulkFinishGauge
public import BHPT.TerminalFrozenOrigins
public import BHPT.TerminalPaidResidual

@[expose] public section

namespace BHPT.TerminalMoments
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge BHPT.AtomPrep.PinColor
variable {v g c : Nat}

structure TailProbe (v g c : Nat) where
  guest : Fin g
  host : Fin v
  ink : Fin c
  weight : Fin v→Rat
  bound : ∀ z,Box (weight z) 1

namespace TailProbe
variable (T : TailProbe v g c)

def wires (z : Fin v) : List (BulkWire v g c) :=
  if ne : T.host≠z then [.color (physicalPort (Edge.ofDistinct T.host z ne)) T.ink,
    .color (guestSlotPort T.guest z) T.ink] else []

def scaled (z : Fin v) : Rat := if T.host=z then 0 else (v:Rat)⁻¹*T.weight z

theorem wires_count (z : Fin v) : (T.wires z).length≤2 := by
  unfold wires
  split <;> simp

theorem leaf_of_wire (z : Fin v) (w : BulkWire v g c) (h : w∈T.wires z) :
    (.inl z : Name v g)=w.pair.1 ∨ (.inl z : Name v g)=w.pair.2 := by
  unfold wires at h
  split at h
  · rename_i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · unfold BulkWire.pair BulkWire.atPort
      rw [physical_port_literal]
      unfold Edge.ofDistinct
      split <;> simp [atomPair,Edge.low,Edge.high]
    · unfold BulkWire.pair BulkWire.atPort
      rw [guest_slot_literal]
      exact .inr rfl
  · cases h

def column (v0 : 0<v) : BulkColumn v g c where
  count := v
  arity := 2
  key := Sum.inl
  coverage L nd Y all := by
    have h : (L.map (Sum.inl : Fin v→Name v g)).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne e => ne (Sum.inl.inj e)))
    have a := List.Nodup.length_le_of_subset h (l₂:=Y) (by
      intro a m
      obtain ⟨z,mem,e⟩ := List.mem_map.mp m
      rw [←e]
      exact all z mem)
    rw [List.length_map] at a
    omega
  wires := T.wires
  width := T.wires_count
  reads := T.leaf_of_wire
  coeff := T.scaled
  cap := (v:Rat)⁻¹
  cap0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  small z := by
    have q := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
    unfold scaled
    split
    · exact ⟨by grind,q⟩
    · have p := (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩).mul (T.bound z)
      rwa [Rat.mul_one] at p

theorem calibrated (v0 : 0<v) : (T.column v0).Calibrated 1 := by
  have e := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  refine ⟨show 0<2 from by decide,?_,?_⟩
  all_goals change (v:Rat)*(v:Rat)⁻¹≤((1:Nat):Rat)
  all_goals rw [e]; decide +kernel

theorem far (v0 : 0<v) (home : Fin g→Fin v→Prop) (r : Nat)
    (apart : ¬Within (hubIncidence home) (r+r) (.inl T.host) (.inr T.guest)) :
    (T.column v0).Far home r := by
  intro z
  change (T.wires z).Pairwise (BulkWire.Separated home r)
  unfold wires
  split
  · rename_i ne
    refine List.pairwise_cons.mpr ⟨?_,by simp⟩
    intro w m
    have eq := List.mem_singleton.mp m
    subst w
    apply BulkGauge.fork (j:=(.inl z)) _ _ apart
    · change atomPair (literalPort (physicalPort (Edge.ofDistinct T.host z ne)))=(.inl T.host,.inl z) ∨
        atomPair (literalPort (physicalPort (Edge.ofDistinct T.host z ne)))=(.inl z,.inl T.host)
      rw [physical_port_literal]
      unfold Edge.ofDistinct
      split <;> simp [atomPair,Edge.low,Edge.high]
    · change atomPair (literalPort (guestSlotPort T.guest z))=(.inr T.guest,.inl z) ∨
        atomPair (literalPort (guestSlotPort T.guest z))=(.inl z,.inr T.guest)
      rw [guest_slot_literal]
      exact .inl rfl
  · exact List.Pairwise.nil

end TailProbe

def rawTerminalSlots (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : Fin c) (ij : Fin g×Fin v) : Bool :=
  decide (P.color st σ (guestSlotPort ij.1 ij.2)=some a)

def rawTerminalGraph (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c) (a : Fin c) : Graph v :=
  ⟨(Edge.complete v).filter (fun e => decide (P.color st σ (physicalPort e)=some a)),
    (Edge.graphComplete v).nodup.filter _⟩

theorem raw_terminal_adj (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : Fin c) {y z : Fin v} (ne : y≠z) :
    (rawTerminalGraph P st σ a).Adj y z ↔ P.color st σ (physicalPort (Edge.ofDistinct y z ne))=some a := by
  constructor
  · rintro ⟨e,m,place⟩
    have tag := of_decide_eq_true (List.mem_filter.mp m).2
    rcases place with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [Edge.canonical_low_high]
      exact tag
    · rw [Edge.canonical_high_low]
      exact tag
  · intro tag
    apply physical_address_adj _ _ _ ne
    exact List.mem_filter.mpr ⟨Edge.mem_complete _,decide_eq_true tag⟩

theorem raw_terminal_slot_survives (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : Fin c) (keep : NativePort v g→Bool) (prot : ∀ x,(st x).protectedBit= !(keep x))
    (term : ∀ i y,(P.stock (guestSlotPort i y)).terminal=a) (i : Fin g) (y : Fin v)
    (h : keep (guestSlotPort i y)=false) :
    rawTerminalSlots P st σ a (i,y)=true := by
  unfold rawTerminalSlots
  apply decide_eq_true
  unfold BulkPaint.color ColorStock.finiteChoice
  rw [prot,h]
  exact congrArg some (term i y)

namespace TailProbe
variable (T : TailProbe v g c) (v0 : 0<v)
variable (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)
variable (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)

theorem actual :
    let st : BulkStatus v g := fun a => P.bank.portState P.rounds d k a ω
    scoreOf ((T.column v0).late P d k ω) σ=
      (v:Rat)⁻¹*
        (((tailIndex (rawTerminalGraph P st σ T.ink) (rawTerminalSlots P st σ T.ink) T.host T.guest).map T.weight).sum) := by
  intro st
  classical
  unfold BulkColumn.late
  rw [(T.column v0).score]
  unfold tailIndex
  rw [sum_filter_as_ite,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  change Fin v at z
  change T.scaled z*productValue ((T.wires z).map (BulkWire.late P d k ω)) σ =
    (v:Rat)⁻¹*(if decide ((rawTerminalGraph P st σ T.ink).Adj T.host z ∧
      rawTerminalSlots P st σ T.ink (T.guest,z)=true) then T.weight z else 0)
  by_cases eq : T.host=z
  · subst z
    have n : ¬(rawTerminalGraph P st σ T.ink).Adj T.host T.host := fun h => Graph.adj_ne h rfl
    simp only [scaled,ite_true,Rat.zero_mul,n,false_and,decide_false,Bool.false_eq_true,ite_false,Rat.mul_zero]
  · have a := raw_terminal_adj P st σ T.ink eq
    simp only [wires,dite_eq_left eq,scaled,ite_eq_right eq,productValue,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Rat.mul_one,BulkWire.late,colorTapeTag,ColorStock.finiteTag,a,
      rawTerminalSlots,decide_eq_true_eq]
    let E := P.color st σ (physicalPort (Edge.ofDistinct T.host z eq))=some T.ink
    let S := P.color st σ (guestSlotPort T.guest z)=some T.ink
    change (v:Rat)⁻¹*T.weight z*(indicator (decide E)*indicator (decide S))=
      (v:Rat)⁻¹*(if E∧S then T.weight z else 0)
    by_cases h : E <;> by_cases s : S <;> simp [h,s,indicator,Rat.mul_zero,Rat.mul_one]

def targetSum (edge : Fin v→Rat) (slot : Fin v→Rat) : Rat :=
  ((List.finRange v).map fun z => (if T.host=z then 0 else T.weight z*edge z*slot z)).sum

theorem expected :
    (T.column v0).Estimate P=(v:Rat)⁻¹*T.targetSum
      (fun z => if ne : T.host≠z then P.density (physicalPort (Edge.ofDistinct T.host z ne),T.ink) else 0)
      (fun z => P.density (guestSlotPort T.guest z,T.ink)) := by
  unfold BulkColumn.Estimate targetSum
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  change Fin v at z
  by_cases ne : T.host≠z
  · simp only [column,scaled,wires,dite_eq_left ne,ite_eq_right ne,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Rat.mul_one]
    change _*_*(P.density _*P.density _)=_ * (_ * P.density _ * P.density _)
    grind
  · have e : T.host=z := Classical.byContradiction ne
    change T.scaled z * _=(v:Rat)⁻¹*(if T.host=z then 0 else _)
    rw [scaled,ite_eq_left e,ite_eq_left e,Rat.zero_mul,Rat.mul_zero]

end TailProbe
end BHPT.TerminalMoments
