module
public import BHPT.AtomBulkFinishNative

@[expose] public section

/-! # Mixed pin and ordinary wires in a single sample

A pin signal asks whether *a specified subfamily* of the copies at
one port wins. In particular it can specify one hub, not the union
of all hubs of a guest. Its address sets may safely be enlarged to
those of a color signal at the same port. This is used for joint
tests, not for independence of two outcomes at the same port.
-/

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {v g c : Nat}

abbrev BulkLine (v g : Nat) := Line (Edge.complete v).length (slotTable g v).length
abbrev BulkKeep (v g : Nat) := NativePort v g→Bool
noncomputable abbrev bulkPlanSize (P : BulkPaint v g c) (k : BulkKeep v g) :=
  (P.bank.prepared P.rounds k).colored.length

inductive BulkWire (v g c : Nat)
  | color (port : NativePort v g) (ink : Fin c)
  | pin (port : NativePort v g) (ink : Fin c) (scope : BulkLine v g→Bool)
      (locality : ∀ t,scope t=true→touch port t)

namespace BulkWire
variable (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)

def atPort : BulkWire v g c→BulkColor v g c
  | color u a | pin u a _ _ => (u,a)

def pair (w : BulkWire v g c) : Name v g × Name v g :=
  atomPair (literalPort w.atPort.1)

def early : BulkWire v g c→ReadTerm (NativePort v g)
  | color u a => nativeForecastTerm P.bank P.rounds P.stock (u,a)
  | pin u _ scope loc =>
    ⟨nativeForecastNeighborhood P.bank u,P.bank.forecast P.rounds scope,by
      intro a b eq
      apply forecast_reads P.bank.lines (2^P.rounds)
        (fun e => P.bank.scale*P.bank.mass e) scope a b
      intro x hx
      obtain ⟨e,h,he⟩ := List.mem_flatMap.mp hx
      obtain ⟨m,use⟩ := List.mem_filter.mp h
      exact eq x (List.mem_cons_of_mem u (List.mem_flatMap.mpr
        ⟨e,List.mem_filter.mpr ⟨m,decide_eq_true (loc e use)⟩,he⟩))⟩

theorem early_support (w : BulkWire v g c) :
    (early P w).addresses=nativeForecastNeighborhood P.bank w.atPort.1 := by
  cases w <;> rfl

theorem early_unit (w : BulkWire v g c) (a : BulkKeep v g) :
    0≤(early P w).eval a ∧ (early P w).eval a≤1 := by
  cases w with
  | color u j => exact native_forecast_unit P.bank P.rounds u (P.stock u) j a
  | pin u j f h =>
    exact ⟨P.bank.forecast_nonneg P.rounds f a,P.bank.forecast_cap P.rounds f a u h⟩

noncomputable def middle : BulkWire v g c→ReadTerm (PlanAddress (bulkPlanSize P k))
  | color u a => P.bank.fiberColorRead P.rounds d k u (P.stock u) a
  | pin u a scope loc => by
    let L := P.bank.prepared P.rounds k
    let lines := fun i : Fin L.colored.length => L.colored[i.val].1
    let sub := markCopies lines scope
    refine ⟨(P.bank.fiberColorRead P.rounds d k u (P.stock u) a).addresses,
      groupOccupied L.plan d sub,?_⟩
    intro ω σ eq
    apply group_reads L.plan d sub ω σ
    intro x hx
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hx
    obtain ⟨h,use⟩ := List.mem_filter.mp hi
    apply eq
    change x∈groupReadSet lines P.rounds d (markCopies lines (fun e => decide (touch u e)))
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨h,decide_eq_true (loc (lines i) use)⟩,m⟩

theorem middle_support (w : BulkWire v g c) :
    (middle P d k w).addresses=
    (P.bank.fiberColorRead P.rounds d k w.atPort.1 (P.stock w.atPort.1) w.atPort.2).addresses := by
  cases w <;> rfl

theorem middle_unit (w : BulkWire v g c) (a : PlanAddress (bulkPlanSize P k)→Bool) :
    0≤(middle P d k w).eval a ∧ (middle P d k w).eval a≤1 := by
  cases w with
  | color u j => exact fiber_color_term_unit P.bank P.rounds d k P.stock (u,j) a
  | pin u j f h =>
    simp only [middle,groupOccupied,indicator]
    split <;> exact ⟨by decide,by decide⟩

noncomputable def late (ω : PlanAddress (bulkPlanSize P k)→Bool) :
    BulkWire v g c→ReadTerm (ColorAddress (NativePort v g) c)
  | color u a => colorTapeTag P.stock (fun x => P.bank.portState P.rounds d k x ω) (u,a)
  | pin u a f h =>
    ⟨colorPortAddresses P.stock u,fun _ => (middle P d k (.pin u a f h)).eval ω,fun _ _ _ => rfl⟩

theorem late_support (ω : PlanAddress (bulkPlanSize P k)→Bool) (w : BulkWire v g c) :
    (late P d k ω w).addresses=colorPortAddresses P.stock w.atPort.1 := by
  cases w <;> rfl

theorem late_unit (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (w : BulkWire v g c) (a : BulkTape v g c) :
    0≤(late P d k ω w).eval a ∧ (late P d k ω w).eval a≤1 := by
  cases w with
  | color u j =>
    exact finite_color_term_unit P.stock
      (fun x => P.bank.portState P.rounds d k x ω) (u,j) a
  | pin u j f h => exact middle_unit P d k (.pin u j f h) ω

theorem late_mean (ω : PlanAddress (bulkPlanSize P k)→Bool) (w : BulkWire v g c) :
    expectation (colorTapeProb P.stock) (colorTapeAddresses P.stock (allNativePorts v g))
      (late P d k ω w).eval=(middle P d k w).eval ω := by
  cases w with
  | color u j =>
    exact color_tape_tag_mean P.stock (fun x => P.bank.portState P.rounds d k x ω)
      (allNativePorts v g) (addresses_nodup ..) (u,j) (address_mem u)
  | pin u j f h => exact exp_const _ _ _

noncomputable def midMean (s : Rat) (w : BulkWire v g c) : Rat :=
  expectation (planProb s) (planAddresses (bulkPlanSize P k) P.rounds) (middle P d k w).eval

theorem midMean_unit (s : Rat) (s0 : 0≤s) (s1 : s≤1) (w : BulkWire v g c) :
    0≤midMean P d k s w ∧ midMean P d k s w≤1 := by
  let L := planAddresses (bulkPlanSize P k) P.rounds
  have law (x) (_ : x∈L) := tagged_law s s0 s1 x.2
  have lo := exp_mono (planProb s) L law (fun _ => 0) (middle P d k w).eval
    (fun a => (middle_unit P d k w a).1)
  have hi := exp_mono (planProb s) L law (middle P d k w).eval (fun _ => 1)
    (fun a => (middle_unit P d k w a).2)
  rw [exp_const] at lo hi
  exact ⟨lo,hi⟩

theorem midMean_close (s lo e : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds) (w : BulkWire v g c) :
    Box (midMean P d k s w - (early P w).eval k) e := by
  cases w with
  | color u a =>
    exact native_color_forecast_error P.bank P.rounds d s lo e s0 s1 lo0 lo1 e0 gain
      u (P.stock u) a k
  | pin u a f h =>
    have ex x y hx hy : Share x y := (share_iff x y).mpr ⟨u,h x hx,h y hy⟩
    have r := P.bank.occupancy_forecast P.rounds d s s0 s1 lo lo0 lo1 f ex k
    have q0 := P.bank.forecast_nonneg P.rounds f k
    have q1 := P.bank.forecast_cap P.rounds f k u h
    have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right gain q0) r.1
    have b := Rat.mul_le_mul_of_nonneg_left q1 e0
    change Box (P.bank.conditionalOccupancy P.rounds d s f k-P.bank.forecast P.rounds f k) e
    exact ⟨by grind,by have a := r.2; grind⟩

def prediction (w : BulkWire v g c) : Rat :=
  expectation P.keepRate (allNativePorts v g) (early P w).eval

def Separated (home : Fin g→Fin v→Prop) (r : Nat) (w z : BulkWire v g c) : Prop :=
  ¬PairWithin (hubIncidence home) r w.pair z.pair

theorem early_product (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (L : List (BulkWire v g c)) (sep : L.Pairwise (Separated home 4)) :
    expectation P.keepRate (allNativePorts v g) (productValue (L.map (early P)))=
      (L.map (prediction P)).prod := by
  rw [disjoint_product_many _ _ (addresses_nodup ..),List.map_map]
  · rfl
  · intro a _
    exact address_mem a
  · apply List.pairwise_map.mpr
    refine sep.imp ?_
    intro x y b
    rw [early_support,early_support]
    exact native_forecast_separate P.bank home names x.atPort.1 y.atPort.1 b

theorem middle_product (s : Rat) (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (L : List (BulkWire v g c))
    (sep : L.Pairwise (Separated home (4*(P.rounds*(d+1))+2))) :
    expectation (planProb s) (planAddresses (bulkPlanSize P k) P.rounds)
      (productValue (L.map (middle P d k)))=(L.map (midMean P d k s)).prod := by
  rw [disjoint_product_many _ _ (plan_addresses_nodup ..),List.map_map]
  · rfl
  · intro a ha
    obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    rw [middle_support] at ha
    let L := P.bank.prepared P.rounds k
    let lines := fun i : Fin L.colored.length => L.colored[i.val].1
    change a∈groupReadSet lines P.rounds d (markCopies lines (fun e => decide (touch u.atPort.1 e))) at ha
    exact group_read_sub ha
  · apply List.pairwise_map.mpr
    refine sep.imp ?_
    intro x y b
    rw [middle_support,middle_support]
    exact P.bank.fiber_color_separate home names P.rounds d k P.stock x.atPort y.atPort b

theorem late_product (ω : PlanAddress (bulkPlanSize P k)→Bool) (home : Fin g→Fin v→Prop)
    (r : Nat) (L : List (BulkWire v g c)) (sep : L.Pairwise (Separated home r)) :
    expectation (colorTapeProb P.stock) (colorTapeAddresses P.stock (allNativePorts v g))
      (productValue (L.map (late P d k ω)))=productValue (L.map (middle P d k)) ω := by
  rw [disjoint_product_many _ _ (color_tape_addresses_nodup P.stock _ (addresses_nodup ..)),List.map_map]
  · unfold productValue
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun w _ => late_mean P d k ω w))
  · intro a ha
    obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    rw [late_support] at ha
    exact List.mem_flatMap.mpr ⟨u.atPort.1,address_mem _,ha⟩
  · apply List.pairwise_map.mpr
    refine sep.imp ?_
    intro x y b a hy hx
    rw [late_support] at hy hx
    have q := (color_addresses_one_port P.stock x.atPort.1 hx).symm.trans
      (color_addresses_one_port P.stock y.atPort.1 hy)
    apply b
    unfold pair
    rw [q]
    exact pair_self _ _ _

end BulkWire
end BHPT.AtomPrep.PinMerge
