module
public import BHPT.AtomBulkFinishPrimary

@[expose] public section

/-! # Actual one- and two-role predictions on the public tape

The input sample belongs to the whole public catalogue. A single
gate controls each price *after* the commitments of the anchors.
Off that gate the actual probability is exactly zero, not a term
absorbed into an uncomputed relative error.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern

variable {v g c K D b r : Nat} {α ρ ε μ δ e : Rat}
  {P : BulkPaint v g c} {S : AtomTemplate v g}
  {st : BulkStatus v g} {σ : BulkTape v g c}
  {A : PublicBulk P K D b r α ρ} {J : BulkMenu S P}

structure BulkWindow (A : PublicBulk P K D b r α ρ)
    (st : BulkStatus v g) (σ : BulkTape v g c) (δ e ε μ : Rat) : Prop where
  sizes : ∃ C h n d,bulkTestCutoff K c C h α ρ ε≤v ∧ BulkSizes v C h D b r n d
  sample : A.Sample st σ δ e
  loss : 0≤e
  constant : 1≤α
  static : 0<ε
  min : 0<μ
  raw : 0≤rowError K α ρ δ e
  slack : μ+rowError K α ρ δ e+ε≤1

structure BulkRules (J : BulkMenu S P) (α : Rat) where
  p : Rat
  lo : 0≤p
  cap : (v:Rat)*p≤α
  steps : List (RevealStep v p)
  size : steps.length=S.free
  prior : J.ideal.mass=BulkPrior.point steps

noncomputable def roleError (K : Nat) (α ρ δ e ε μ : Rat) : Rat :=
  let a := rowError K α ρ δ e
  (a+(ρ^36)⁻¹*ε+(α^3/(ρ^36))*(a+ε))/μ

noncomputable def PublicBulk.admits (A : PublicBulk P K D b r α ρ)
    (J : BulkMenu S P) (X : Trace v) : Bool :=
  (((A.sparse J.item).ground A.roster r).exclusions S).pass X

namespace BulkWindow

variable (W : BulkWindow A st σ δ e ε μ)

include W

theorem err0 : 0≤roleError K α ρ δ e ε μ := by
  have u := W.constant
  have u0 : 0≤α := by grind
  have a := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) A.positive))
  have z := Rat.le_of_lt W.static
  have x := Rat.mul_nonneg (Rat.pow_nonneg (n:=3) u0) a
  unfold roleError
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_nonneg (Rat.add_nonneg (Rat.add_nonneg W.raw (Rat.mul_nonneg a z))
    (Rat.mul_nonneg x (Rat.add_nonneg W.raw z))) (Rat.le_of_lt (Rat.inv_pos.mpr W.min))

theorem blocked (m : A.Active st σ J) (H : BulkPattern v) (len : H.length=S.free)
    (stop : A.admits J (pins H)=false) :
    J.probability st σ H=0 := by
  obtain ⟨_,_,_,_,N,s⟩ := W.sizes
  have f := A.feasible N s J m.1 H len
  apply J.unsupported m.2 H len
  exact fun C eq => Bool.false_ne_true (stop.symm.trans (f.mp ⟨C,eq⟩))

theorem gate (m : A.Active st σ J) (T : BulkRules J α)
    (H : BulkPattern v) (len : H.length=S.free) (few : (pins H).length≤3) :
    let scale := (v:Rat)^(pins H).length
    Box (scale*J.probability st σ H -
      (if A.admits J (pins H) then scale*(J.toll st σ H*price T.steps H) else 0))
      (roleError K α ρ δ e ε μ) := by
  dsimp only
  cases yes : A.admits J (pins H) with
  | false =>
    rw [W.blocked m _ len yes,Rat.mul_zero]
    have q := W.err0
    simp only [Bool.false_eq_true,ite_false]
    unfold Box
    grind
  | true =>
    obtain ⟨_,_,_,_,N,s⟩ := W.sizes
    obtain ⟨C,eq⟩ := (A.feasible N s J m.1 H len).mpr yes
    subst H
    have g := PublicBulk.prescription W.sample W.loss m W.static W.min
      (bulk_test_size N s).2.2 W.slack W.raw C few T.lo W.constant T.cap T.steps T.size T.prior
    dsimp only at g
    rw [C.priced st σ T.steps T.size T.prior] at g
    exact g

/-- Pre-averaging (D), including the zero case on a prohibited site. -/
theorem role (m : A.Active st σ J) (T : BulkRules J α)
    (R : RootedBulk S) (x : Fin S.free) (y : Fin v) (ok : ¬R.Special x.val) :
    Box ((v:Rat)*J.role st σ x y -
      (if A.admits J [y] then (v:Rat)*
        ((slotFactor P st σ (J.slot x) S.guest y * J.primaryFactor st σ R x.val y)*
          price T.steps (single S.free x.val y)) else 0))
      (roleError K α ρ δ e ε μ) := by
  obtain ⟨l,k⟩ := single_size _ _ y x.isLt
  have q := W.gate m T _ l (by rw [k];simp)
  dsimp only at q
  rw [k,J.ordinary_toll st σ R x y ok,List.length_singleton,Rat.pow_succ,Rat.pow_zero,
    Rat.one_mul] at q
  exact q

theorem internal (m : A.Active st σ J) (T : BulkRules J α)
    (R : RootedBulk S) (t : LocalEdge S) (mem : t∈S.graph.edges)
    (inside : t.high.val<S.free) (y z : Fin v)
    (fst : ¬R.Special t.low.val) (snd : ¬R.Special t.high.val) :
    Box ((v:Rat)^2*J.arc st σ t y z -
      (if A.admits J [y,z] then (v:Rat)^2*
        ((edgeFactor P st σ (J.edge t) y z *
          (slotFactor P st σ (J.slot ⟨t.low.val,edge_free J.incident t mem⟩) S.guest y *
          (slotFactor P st σ (J.slot ⟨t.high.val,inside⟩) S.guest z *
           J.primaryFactor st σ R t.high.val z))) *
         price T.steps (double S.free t.low.val t.high.val y z)) else 0))
      (roleError K α ρ δ e ε μ) := by
  have o : t.low.val<t.high.val := t.property
  obtain ⟨l,k⟩ := double_size _ _ _ y z o inside
  have q := W.gate m T _ l (by rw [k];simp)
  dsimp only at q
  rw [k,J.internal_toll st σ R t mem inside y z fst snd] at q
  rw [BulkMenu.arc,edgeWord,dite_eq_left inside]
  exact q

end BulkWindow

end BHPT.AtomPrep.PinMerge
