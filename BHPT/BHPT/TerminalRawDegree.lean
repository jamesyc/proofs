module
public import BHPT.TerminalTailSameTape
public import BHPT.TerminalDegreeSpend

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep AtomPrep.PinMerge AtomPrep.PinColor
variable {v g c : Nat}

namespace TerminalDegreeProbe
variable (y : Fin v) (a : Fin c)

def wires (z : Fin v) : List (BulkWire v g c) :=
  if h : y≠z then [.color (physicalPort (Edge.ofDistinct y z h)) a] else []

def coefficient (z : Fin v) : Rat := if y=z then 0 else (v:Rat)⁻¹

theorem key (z : Fin v) (w : BulkWire v g c) (h : w∈wires y a z) :
    (.inl z : Name v g)=w.pair.1 ∨ (.inl z : Name v g)=w.pair.2 := by
  unfold wires at h
  split at h
  · have e := List.mem_singleton.mp h
    subst w
    unfold BulkWire.pair BulkWire.atPort
    rw [physical_port_literal]
    unfold Edge.ofDistinct
    split <;> simp [atomPair,Edge.low,Edge.high]
  · cases h

def column (v0 : 0<v) : BulkColumn v g c where
  count := v
  arity := 1
  key := Sum.inl
  coverage L nd Y all := by
    have h : (L.map (Sum.inl : Fin v→Name v g)).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne e => ne (Sum.inl.inj e)))
    have z := List.Nodup.length_le_of_subset h (l₂:=Y) (by
      intro p m
      obtain ⟨z,mem,e⟩ := List.mem_map.mp m
      rw [←e]
      exact all z mem)
    simpa only [List.length_map,Nat.one_mul] using z
  wires := wires y a
  width z := by unfold wires; split <;> simp
  reads := key y a
  coeff := coefficient y
  cap := (v:Rat)⁻¹
  cap0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  small z := by
    have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
    unfold coefficient
    split
    · exact ⟨by grind,p⟩
    · exact ⟨by grind,Rat.le_refl⟩

theorem ready (v0 : 0<v) (home : Fin g→Fin v→Prop) (r : Nat) :
    (column (g:=g) y a v0).Calibrated 1 ∧ (column y a v0).Far home r := by
  have e := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  refine ⟨⟨Nat.zero_lt_one,?_,?_⟩,?_⟩
  · change (v:Rat)*(v:Rat)⁻¹≤((1:Nat):Rat)
    rw [e]
    decide +kernel
  · change (v:Rat)*(v:Rat)⁻¹≤((1:Nat):Rat)
    rw [e]
    decide +kernel
  · intro z
    change (wires y a z).Pairwise (BulkWire.Separated home r)
    unfold wires
    split <;> simp

theorem realized (v0 : 0<v) (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c) :
    let st : BulkStatus v g := fun p=>P.bank.portState P.rounds d k p ω
    scoreOf ((column y a v0).late P d k ω) σ=
      (v:Rat)⁻¹*((rawTerminalGraph P st σ a).degree y:Rat) := by
  intro st
  classical
  unfold BulkColumn.late
  rw [BulkColumn.score,←host_neighbors_degree]
  have eq : (((hostNeighbors (rawTerminalGraph P st σ a) y).length:Nat):Rat)=
      ((List.finRange v).map (fun z=>if decide ((rawTerminalGraph P st σ a).Adj y z) then (1:Rat) else 0)).sum := by
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
    rfl
  rw [eq,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  change Fin v at z
  change coefficient y z*productValue ((wires y a z).map (BulkWire.late P d k ω)) σ=_
  by_cases h : y=z
  · have n : ¬(rawTerminalGraph P st σ a).Adj y z := fun e=>Graph.adj_ne e h
    simp only [coefficient,ite_eq_left h,decide_eq_false n,Bool.false_eq_true,ite_false,Rat.mul_zero,Rat.zero_mul]
  · simp only [coefficient,ite_eq_right h,wires,dite_eq_left h,List.map_cons,List.map_nil,
      productValue,List.prod_cons,List.prod_nil,Rat.mul_one,BulkWire.late,colorTapeTag,ColorStock.finiteTag,
      raw_terminal_adj P st σ a h,indicator,decide_eq_true_eq]
    rfl

theorem forecast (v0 : 0<v) {B : NativeBank v g} {C : SColorScale} (T : SColorTargets B C)
    (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (prot : C.ρ<1)
    (sym : ∀ x z,T.ideal x z=T.ideal z x) :
    let P := T.bulkPaint n scale prot
    let μ := C.leaf-2*C.ε
    (column (g:=g) y (1:Fin 5) v0).Estimate P=
      (v:Rat)⁻¹*(μ*anchorSum (T.ideal y)-μ*T.ideal y y) := by
  intro P μ
  let L := List.finRange v
  have diag : (L.map (fun z=>if y=z then μ*T.ideal y z else 0)).sum=μ*T.ideal y y := by
    have m : (L.filter (fun z=>decide (y=z))).Perm [y] := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      intro z
      simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_singleton]
      exact Eq.comm
    have f := sum_filter_as_ite L (fun z=>decide (y=z)) (fun z=>μ*T.ideal y z)
    simp only [decide_eq_true_eq] at f
    rw [←f,rat_sum_perm m,List.map_singleton,List.sum_singleton]
  have terms : (L.map (fun z=>if y=z then 0 else μ*T.ideal y z)).sum=
      μ*anchorSum (T.ideal y)-μ*T.ideal y y := by
    unfold anchorSum
    rw [←diag,←rat_sum_map_scale,←rat_sum_map_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    by_cases e : y=z
    · rw [ite_eq_left e,ite_eq_left e,Rat.sub_self]
    · rw [ite_eq_right e,ite_eq_right e]
      grind
  rw [←terms,←rat_sum_map_scale]
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  change Fin v at z
  change coefficient y z*((wires y (1:Fin 5) z).map (BulkWire.prediction P)).prod=_
  by_cases h : y=z
  · simp only [coefficient,h,ite_true,Rat.zero_mul,Rat.mul_zero]
  · simp only [coefficient,ite_eq_right h,wires,dite_eq_left h,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Rat.mul_one,BulkWire.prediction]
    change (v:Rat)⁻¹*((T.bulkPaint n scale prot).density (physicalPort (Edge.ofDistinct y z h),1))=_
    rw [T.exact_color_density,T.physical_colors]
    change (v:Rat)⁻¹*(μ*T.ideal (Edge.ofDistinct y z h).low (Edge.ofDistinct y z h).high)=_
    unfold Edge.ofDistinct
    split
    · rfl
    · change (v:Rat)⁻¹*(μ*T.ideal z y)=(v:Rat)⁻¹*(μ*T.ideal y z)
      rw [sym z y]
end TerminalDegreeProbe
end BHPT.TerminalMoments
