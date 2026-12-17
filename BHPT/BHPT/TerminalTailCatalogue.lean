module
public import BHPT.TerminalTailIdeal

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge AtomPrep.PinColor
variable {m v g : Nat} {B : NativeBank v g} {C : SColorScale}

namespace TailProbe
variable (X : TailProbe v g 5)

theorem cost_at_most_two (v0 : 0<v) (P : BulkPaint v g 5) : (X.column v0).cost P≤2 := by
  let w := (v:Rat)⁻¹
  have w0 : 0≤w := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have est z (_ : z∈List.finRange v) :
      ((X.column v0).coeff z).abs*(((X.column v0).wires z).length:Rat)*
          (((X.column v0).wires z).map (BulkWire.allow P)).prod≤2*w := by
    have a : ((X.column v0).coeff z).abs≤w := by
      let u := (X.column v0).coeff z
      have t : Box u w := (X.column v0).small z
      change u.abs≤w
      by_cases h : 0≤u
      · rw [Rat.abs_of_nonneg h]
        exact t.2
      · rw [Rat.abs_of_nonpos (by grind : u≤0)]
        have p := t.1
        grind
    change (X.scaled z).abs*((X.wires z).length:Rat)*((X.wires z).map (BulkWire.allow P)).prod≤2*w
    by_cases h : X.host=z
    · rw [wires,dite_eq_right (not_not_intro h)]
      change (X.scaled z).abs*0*1≤2*w
      rw [Rat.mul_zero,Rat.zero_mul]
      exact Rat.mul_nonneg (by decide : (0:Rat)≤2) w0
    · simp only [wires,dite_eq_left h,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,BulkWire.allow,Rat.mul_one]
      change (X.scaled z).abs*2≤2*w
      have b := Rat.mul_le_mul_of_nonneg_right a (by decide : (0:Rat)≤2)
      change (X.scaled z).abs*2≤w*2 at b
      rwa [Rat.mul_comm w 2] at b
  have a := rat_sum_map_le _ _ (fun _=>2*w) est
  rw [rat_sum_const,List.length_finRange] at a
  have p := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have q : (v:Rat)*(2*w)=2 := by
    dsimp only [w]
    grind
  rwa [q] at a

theorem S_tail (T : SColorTargets B C) (v0 : 0<v) (n : Nat)
    (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1) (ink : X.ink=1)
    (sym : ∀ x y,T.ideal x y=T.ideal y x)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.bulkPaint n scale protect) keep)→Bool) (σ : BulkTape v g 5)
    {F : Family g} (L : Leaf.Frames F v)
    (S D Q : Nat)
    (δ e : Rat) (e0 : 0≤e)
    (obs : Box (scoreOf ((X.column v0).late (T.bulkPaint n scale protect) d keep ω) σ-
      (X.column v0).Estimate (T.bulkPaint n scale protect)) (3*δ+(X.column v0).cost (T.bulkPaint n scale protect)*e))
    (H : let P := T.bulkPaint n scale protect
      let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d keep a ω
      ProtectedSurvival (notTerminal P.stock st σ) (Leaf.paidResidual L) (Leaf.unpaidSeats L))
    (upper : let P := T.bulkPaint n scale protect
      let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d keep a ω
      (Leaf.paidResidual L).degree X.host≤(rawTerminalGraph P st σ 1).degree X.host+S)
    (edge : ∀ y,(oldNeighbors H.old y).length≤D)
    (seat : (H.masked X.guest).length≤Q) :
    let P := T.bulkPaint n scale protect
    let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d keep a ω
    Box
      (X.seen (Leaf.paidResidual L) (Leaf.reservedSeats L (rawTerminalSlots P st σ 1))-
        X.model (physicalAim T X.host) (seatAim T X.guest))
      ((3*δ+2*e+(2*C.ε*C.stock⁻¹+(v:Rat)⁻¹))*(v:Rat)+((S+2*D+Q:Nat):Rat)) := by
  intro P st
  have Xink : X.ink=1 := ink
  have dye (u) : (P.stock u).terminal=1 := rfl
  let R := Leaf.paidResidual L
  let M := Leaf.reservedSeats L (rawTerminalSlots P st σ 1)
  have cut := X.cost_at_most_two v0 (T.bulkPaint n scale protect)
  have money : 3*δ+(X.column v0).cost (T.bulkPaint n scale protect)*e ≤ 3*δ+2*e := by
    have le := Rat.mul_le_mul_of_nonneg_right cut e0
    grind
  have fog := raw_terminal_symmetric_change P st σ 1 dye R (Leaf.unpaidSeats L) H S D
    X.host upper (edge X.host)
  have row : ∀ z,z∉H.masked X.guest→M (X.guest,z)=rawTerminalSlots P st σ X.ink (X.guest,z) := by
    rw [Xink]
    exact raw_terminal_slot_agree P st σ 1 dye L H X.guest
  have result := X.normalized_finish v0 P d keep ω σ R M (physicalAim T X.host) (seatAim T X.guest)
    (H.masked X.guest) _ _ (obs.weaken money) (X.exact_S_forecast T v0 n scale protect ink sym) row
  have b := Rat.natCast_le_natCast.mpr fog
  have s := Rat.natCast_le_natCast.mpr seat
  rw [Xink] at result
  simp only [Rat.natCast_add] at b ⊢
  exact result.weaken (by grind)

end TailProbe

namespace FrozenOrigins
variable (A : FrozenOrigins m v g) (M : Rat)
variable (W : ∀ u y z,Box ((A.coeffs M).weight u y z) 1)

def tailProbe (u : Fin m) (y : Fin v) : TailProbe v g 5 :=
  ⟨A.guest u,y,1,(A.coeffs M).weight u y,W u y⟩

def tailPairs (m v : Nat) : List (Fin m×Fin v) :=
  (List.finRange m).flatMap fun u=>(List.finRange v).map fun y=>(u,y)

theorem tail_pairs_length : (tailPairs m v).length=m*v := by
  have len (L : List (Fin m)) :
      (L.flatMap fun u=>(List.finRange v).map fun y=>(u,y)).length=L.length*v := by
    induction L with
    | nil => simp
    | cons u T ih => simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
        ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  simpa only [tailPairs,List.length_finRange] using len (List.finRange m)

theorem tail_pair_mem (u : Fin m) (y : Fin v) : (u,y)∈tailPairs m v :=
  List.mem_flatMap.mpr ⟨u,List.mem_finRange u,List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩⟩

noncomputable def tailMenu (v0 : 0<v) (home : Fin g→Fin v→Prop) (r : Nat) :
    List (BulkColumn v g 5) := by
  classical
  exact ((tailPairs m v).filter fun uy =>
      decide (¬Within (hubIncidence home) (r+r) (.inl uy.2) (.inr (A.guest uy.1)))).map
      fun uy=>(A.tailProbe M W uy.1 uy.2).column v0

theorem tail_menu_size (v0 : 0<v) (home : Fin g→Fin v→Prop) (r : Nat) :
    (A.tailMenu M W v0 home r).length≤m*v := by
  unfold tailMenu
  rw [List.length_map,←tail_pairs_length]
  exact List.length_filter_le _ _

theorem tail_menu_blocks (v0 : 0<v) (home : Fin g→Fin v→Prop) (r : Nat) :
    ∀ X∈A.tailMenu M W v0 home r,X.Calibrated 1 ∧ X.Far home r ∧ X.arity=2 := by
  classical
  intro X h
  obtain ⟨⟨u,y⟩,mem,rfl⟩ := List.mem_map.mp h
  have a : ¬Within (hubIncidence home) (r+r) (.inl y) (.inr (A.guest u)) :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  exact ⟨(A.tailProbe M W u y).calibrated v0,(A.tailProbe M W u y).far v0 home r a,rfl⟩

theorem tail_menu_mem (v0 : 0<v) (home : Fin g→Fin v→Prop) (r : Nat)
    (u : Fin m) (y : Fin v) (far : ¬Within (hubIncidence home) (r+r) (.inl y) (.inr (A.guest u))) :
    (A.tailProbe M W u y).column v0∈A.tailMenu M W v0 home r := by
  classical
  exact List.mem_map.mpr ⟨(u,y),List.mem_filter.mpr ⟨tail_pair_mem u y,decide_eq_true far⟩,rfl⟩

theorem tail_observable (P : TerminalRoster m v g) (guest : P.guest=A.guest)
    (T : SColorTargets B C) (phy : A.physical=fun a=>TailProbe.physicalAim T a.1 a.2)
    (seat : A.mask=TailProbe.seatAim T) (R : Graph v) (allow : Fin g×Fin v→Bool)
    (u : Fin m) (y : Fin v) :
    A.observedTest M P R allow (.tail u y)-A.idealTest M (.tail u y)=
      (A.tailProbe M W u y).seen R allow-
      (A.tailProbe M W u y).model (TailProbe.physicalAim T y) (TailProbe.seatAim T (A.guest u)) := by
  unfold observedTest idealTest tailIdeal TailProbe.model TailProbe.seen
  rw [phy,seat]
  change ((tailIndex R allow y (P.guest u)).map ((A.coeffs M).weight u y)).sum-
    _=((tailIndex R allow y (A.guest u)).map ((A.coeffs M).weight u y)).sum-_
  rw [guest]
  rfl

end FrozenOrigins
end BHPT.TerminalMoments
