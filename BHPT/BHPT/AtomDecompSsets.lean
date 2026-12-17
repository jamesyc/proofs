module
public import BHPT.AtomDecompStarget

@[expose] public section

/-! A single finite menu suffices for all delayed crops, every
one- or two-step witness, either oriented port, and all host masks
of bounded width. The path selector is fixed independently of any
crop and includes each of direct, bridge-only and all earlier links. -/
namespace BHPT.AtomPrep
open Decomp
namespace SmallMenu

def routes : List (List Hop) :=
  [[],[.direct],[.bridge],[.both],
   [.direct,.direct],[.direct,.bridge],[.direct,.both],
   [.bridge,.direct],[.bridge,.bridge],[.bridge,.both],
   [.both,.direct],[.both,.bridge],[.both,.both]]

theorem routes_size : routes.length=13 := rfl

theorem route_iff {p : List Hop} : p∈routes ↔ p.length≤2 := by
  constructor
  · intro m
    simp only [routes,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · intro m
    match p with
    | [] => simp [routes]
    | [s] => cases s <;> simp [routes]
    | [s,t] => cases s <;> cases t <;> simp [routes]
    | _::_::_::_ => simp at m

def tests (v k : Nat) := catalogue routes v k

theorem paid (v k e : Nat)
    (density : 5≤e) (width : k≤v/2^(2*e)) (room : 14*2^(2*e)≤v) :
    (tests v k).length < 2^(v/2^e) :=
  budget routes v k e density width room

theorem tested {v k : Nat} {p : List Hop} {Y : List (Fin v)} :
    (p,Y)∈tests v k ↔ p.length≤2 ∧ Y∈hosts v k := by
  rw [tests,catalogue_mem,route_iff]

end SmallMenu

namespace AtomDecomposition
variable {g K N w v k : Nat} {F : Family g} {L : Fin g→Nat}
    {D U : AtomDecomposition F K}

theorem charge_shape (U : AtomDecomposition F K) (p : List Hop)
    (f : (i : Fin g)→Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool)
    (y : Fin v) :
    U.chargeAt p f near y=
      U.mass (onSet (U.tariff p) f ((List.finRange v).filter (fun x => near x y))) := by
  rw [mass,Orientation.series_map]
  unfold onSet tariff
  simp only [chargeAt,testAt,Tariff.filter,List.mem_filter,List.mem_finRange,true_and]

def SmallCapture (U : AtomDecomposition F K) (k cap : Nat)
    (f : (i : Fin g)→Fin (F i).order→Fin v) :=
  ∀ t∈SmallMenu.tests v k,U.mass (onSet (U.tariff t.1) f t.2)≤cap

theorem SmallCapture.at_ball {f : (i : Fin g)→Fin (F i).order→Fin v} {cap}
    (m : U.SmallCapture k cap f) (p) (short : p.length≤2)
    (near : Fin v→Fin v→Bool) (y : Fin v)
    (n : ((List.finRange v).filter (fun x => near x y)).length≤k) :
    U.chargeAt p f near y≤cap := by
  rw [U.charge_shape]
  exact m (p,_) (SmallMenu.tested.mpr ⟨short,SmallMenu.include_filter _ n⟩)

theorem SmallCapture.bill_union {f : (i : Fin g)→Fin (F i).order→Fin v} {cap}
    (m : U.SmallCapture k cap f) (B : D.Costed w N L) (h : D.Recrop U)
    (R : D.Expansion) (a : Fin D.jobs.length→Nat) (slot : Fin g→Fin v→Bool) (edge : Edge v→Bool)
    (within : ∀ j,a j≤(R.table f slot edge j).rowWeight)
    (near : Fin v→Fin v→Bool) (y : Fin v)
    (n : ((List.finRange v).filter (fun x => near x y)).length≤k) :
    ((List.finRange g).map fun i => R.lostWeight i a (f i) near y).sum≤2*cap := by
  rw [Nat.two_mul]
  exact Nat.le_trans (h.prior_column B R a f slot edge within near y)
    (Nat.add_le_add (m.at_ball [] (by decide) near y n) (m.at_ball [.direct] (by decide) near y n))

end AtomDecomposition
end BHPT.AtomPrep
