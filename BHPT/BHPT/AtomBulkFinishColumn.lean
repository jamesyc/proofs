module
public import BHPT.AtomBulkFinishFee

@[expose] public section

/-! # Columns on the same three tapes

Unlike an ordinary atom row, the key can be a *guest* and it may
appear in both slots against fixed labels. Alternatively a varying
host may specify both a pin winner and a normal edge. Neither column
is obtained by sampling a second copy of the chamber.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat} {α : Type} [DecidableEq α]

/-- A mixed row can use different varying names on its different wires.
The multiplicity bound is then on the union of touched events, not
on the number of wires, or on the number of possible anchor histories. -/
def BulkColumn.HitBound {n : Nat} (arity : Nat)
    (wires : Fin n→List (BulkWire v g c)) : Prop :=
  ∀ L : List (Fin n), L.Nodup → ∀ Y : List (Name v g),
    (∀ i∈L, ∃ z∈wires i,z.pair.1∈Y ∧ z.pair.2∈Y) → L.length≤arity*Y.length

/-- Single-key columns keep the usual pointwise proof. For a row
containing a guest and its nonhub skeleton image, give the direct
union bound instead. The statistical budgets are identical. -/
abbrev BulkColumn.ValidReads {n : Nat} (arity : Nat) (key : Fin n→Name v g)
    (wires : Fin n→List (BulkWire v g c)) : Bool→Prop
  | false => ∀ i,∀ z∈wires i,key i=z.pair.1 ∨ key i=z.pair.2
  | true => BulkColumn.HitBound arity wires

structure BulkColumn (v g c : Nat) where
  count : Nat
  arity : Nat
  key : Fin count→Name v g
  coverage : ∀ L : List (Fin count),L.Nodup→∀ Y : List (Name v g),
    (∀ i∈L,key i∈Y)→L.length≤arity*Y.length
  wires : Fin count→List (BulkWire v g c)
  width : ∀ i,(wires i).length≤arity
  mixed : Bool := false
  reads : BulkColumn.ValidReads arity key wires mixed
  coeff : Fin count→Rat
  cap : Rat
  cap0 : 0≤cap
  small : ∀ i,Box (coeff i) cap

namespace BulkColumn

theorem hit_bound (C : BulkColumn v g c) : HitBound C.arity C.wires := by
  have e := C.reads
  cases b : C.mixed with
  | false =>
    rw [b] at e
    intro L nd Y hit
    apply C.coverage L nd Y
    intro i m
    obtain ⟨z,hz,h₁,h₂⟩ := hit i m
    rcases e i z hz with h|h
    · exact h.symm ▸ h₁
    · exact h.symm ▸ h₂
  | true =>
    rw [b] at e
    exact e

def Far (C : BulkColumn v g c) (home : Fin g→Fin v→Prop) (r : Nat) : Prop :=
  ∀ i,(C.wires i).Pairwise (BulkWire.Separated home r)

def Estimate (C : BulkColumn v g c) (P : BulkPaint v g c) : Rat :=
  ((List.finRange C.count).map fun i => C.coeff i*((C.wires i).map (BulkWire.prediction P)).prod).sum

def cost (C : BulkColumn v g c) (P : BulkPaint v g c) : Rat :=
  ((List.finRange C.count).map fun i =>
    (C.coeff i).abs*((C.wires i).length:Rat)*((C.wires i).map (BulkWire.allow P)).prod).sum

private theorem prod_unit (L : List β) (z : β→Rat) (b : ∀ u,0≤z u ∧ z u≤1) :
    0≤(L.map z).prod ∧ (L.map z).prod≤1 := by
  induction L with
  | nil => change (0:Rat)≤1 ∧ (1:Rat)≤1; exact ⟨by decide,Rat.le_refl⟩
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons]
    have q := Rat.mul_le_mul_of_nonneg_right (b a).2 ih.1
    rw [Rat.one_mul] at q
    exact ⟨Rat.mul_nonneg (b a).1 ih.1,Rat.le_trans q ih.2⟩

variable (C : BulkColumn v g c)
    (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ z a,0≤(signal z).eval a ∧ (signal z).eval a≤1)

def event (i : Fin C.count) : RangedRead α where
  addresses := productReads ((C.wires i).map signal)
  eval ω := C.coeff i*productValue ((C.wires i).map signal) ω
  reads := fun ω σ eq => congrArg (C.coeff i*·) (reads_product _ ω σ eq)
  width := C.cap
  width_nonneg := C.cap0
  range := by
    intro ω σ
    have lim w := prod_unit (C.wires i) (fun a => (signal a).eval w) (fun a => unit a w)
    have p := lim ω
    have q := lim σ
    change C.coeff i*productValue _ _≤C.coeff i*productValue _ _+C.cap
    unfold productValue
    simp only [List.map_map,Function.comp_def]
    have h := C.small i
    unfold Box at h
    by_cases pos : 0≤C.coeff i
    · have a := Rat.mul_nonneg pos q.1
      have b := Rat.mul_le_mul_of_nonneg_left p.2 pos
      rw [Rat.mul_one] at b
      grind
    · have z : 0≤-(C.coeff i) := by grind
      have a := Rat.mul_nonneg z p.1
      have b := Rat.mul_le_mul_of_nonneg_left q.2 z
      rw [Rat.mul_one] at b
      grind

def row : List (RangedRead α) :=
  (List.finRange C.count).map (C.event signal unit)

theorem score (ω : α→Bool) :
    scoreOf (C.row signal unit) ω =
      ((List.finRange C.count).map fun i =>
        C.coeff i*productValue ((C.wires i).map signal) ω).sum := by
  unfold scoreOf row
  rw [List.map_map]
  rfl

theorem mean (U : List α) (p : α→Rat) :
    expectation p U (scoreOf (C.row signal unit)) =
      ((List.finRange C.count).map fun i => C.coeff i*
        expectation p U (productValue ((C.wires i).map signal))).sum := by
  rw [funext (C.score signal unit),expectation_sum]
  apply congrArg List.sum
  exact List.map_congr_left (fun i _ => exp_scale ..)

variable (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)

def early := C.row (BulkWire.early P) (BulkWire.early_unit P)

noncomputable def middle := C.row (BulkWire.middle P d k) (BulkWire.middle_unit P d k)

noncomputable def late (ω : PlanAddress (bulkPlanSize P k)→Bool) :=
  C.row (BulkWire.late P d k ω) (BulkWire.late_unit P d k ω)

theorem early_mean (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (far : C.Far home 4) :
    expectation P.keepRate (allNativePorts v g) (scoreOf (C.early P))=C.Estimate P := by
  unfold early Estimate
  rw [C.mean]
  apply congrArg List.sum
  exact List.map_congr_left (fun i _ =>
    congrArg (C.coeff i*·) (BulkWire.early_product P home names _ (far i)))

theorem late_mean (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (home : Fin g→Fin v→Prop) (r : Nat) (far : C.Far home r) :
    expectation (colorTapeProb P.stock) (colorTapeAddresses P.stock (allNativePorts v g))
      (scoreOf (C.late P d k ω))=scoreOf (C.middle P d k) ω := by
  unfold late middle
  rw [C.mean,C.score]
  apply congrArg List.sum
  exact List.map_congr_left (fun i _ =>
    congrArg (C.coeff i*·) (BulkWire.late_product P d k ω home r _ (far i)))

theorem middle_mean (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (far : C.Far home (4*(P.rounds*(d+1))+2))
    (s lo e : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds) :
    Box (expectation (planProb s) (planAddresses (bulkPlanSize P k) P.rounds)
      (scoreOf (C.middle P d k))-scoreOf (C.early P) k)
      (C.cost P*e) := by
  let u := BulkWire.midMean P d k s
  let z := fun w => (BulkWire.early P w).eval k
  let A := fun i => C.coeff i*((C.wires i).map u).prod
  let B := fun i => C.coeff i*((C.wires i).map z).prod
  let score := fun i => (C.coeff i).abs*((C.wires i).length:Rat)*
    ((C.wires i).map (BulkWire.allow P)).prod
  have hit (i : Fin C.count) (_ : i∈List.finRange C.count) :
      Box (A i-B i) (e*score i) := by
    have b := (BulkWire.product_bound P d k s lo e s0 s1 lo0 lo1 e0 gain (C.wires i)).2
    have q := (Box.abs_self (C.coeff i)).mul b
    have eq : A i-B i=C.coeff i*(((C.wires i).map u).prod-((C.wires i).map z).prod) := by
      dsimp [A,B]; grind
    have rate : e*score i=(C.coeff i).abs*(((C.wires i).length:Rat)*
        ((C.wires i).map (BulkWire.allow P)).prod*e) := by unfold score; grind
    rw [eq,rate]
    exact q
  have all := sum_box _ _ _ hit
  rw [rat_sum_map_sub,rat_sum_map_scale,Rat.mul_comm e] at all
  unfold middle early
  rw [C.mean,C.score]
  have ea :
      ((List.finRange C.count).map fun i => C.coeff i*
        expectation (planProb s) (planAddresses (bulkPlanSize P k) P.rounds)
          (productValue ((C.wires i).map (BulkWire.middle P d k)))).sum=
      ((List.finRange C.count).map A).sum :=
    congrArg List.sum (List.map_congr_left (fun i _ => congrArg (C.coeff i*·)
      (BulkWire.middle_product P d k s home names _ (far i))))
  rw [ea]
  simpa only [productValue,List.map_map,Function.comp_def,B,z,score,cost] using all

theorem transfer (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (far : C.Far home (4*(P.rounds*(d+1))+2)) (n0 : 0<P.rounds)
    (s lo e δ : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (a : Box (scoreOf (C.early P) k-expectation P.keepRate (allNativePorts v g)
      (scoreOf (C.early P))) δ)
    (b : Box (scoreOf (C.middle P d k) ω-expectation (planProb s)
      (planAddresses (bulkPlanSize P k) P.rounds) (scoreOf (C.middle P d k))) δ)
    (z : Box (scoreOf (C.late P d k ω) σ-expectation (colorTapeProb P.stock)
      (colorTapeAddresses P.stock (allNativePorts v g)) (scoreOf (C.late P d k ω))) δ) :
    Box (scoreOf (C.late P d k ω) σ-C.Estimate P)
      (3*δ+C.cost P*e) := by
  have f4 : C.Far home 4 := fun i => (far i).imp (fun b q =>
    b (pair_widen (d:=4) (e:=4*(P.rounds*(d+1))+2)
      (by have h : 0<P.rounds*(d+1) := Nat.mul_pos n0 (Nat.succ_pos d); omega) q))
  rw [C.early_mean P home names f4] at a
  rw [C.late_mean P d k ω home _ far] at z
  have m := C.middle_mean P d k home names far s lo e s0 s1 lo0 lo1 e0 gain
  have p := z.add (b.add (m.add a))
  exact ⟨by have a := p.1; grind,by have a := p.2; grind⟩

end BulkColumn
end BHPT.AtomPrep.PinMerge
