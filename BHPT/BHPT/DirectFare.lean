module
public import BHPT.EdgePinsNative

@[expose] public section

/-! The first-order part of the direct predecessor product in (F)
can be collected at the predecessor *without* discarding any child.
The mixed term with two predecessors is charged separately. -/
namespace BHPT.AtomPrep.Tariff
open Coins Nibble
variable {α β : Type} [DecidableEq β]

theorem signed_factor (J : List α) (r : α→List β) (f : α→Rat) (g : β→Rat)
    (x : β) :
    signed J r (fun a y => g y*f a) x = g x*signed J r (fun a _ => f a) x := by
  rw [signed_at,signed_at,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  by_cases e : x=y
  · subst y; simp
  simp [e,Rat.mul_zero]

theorem signed_pay (U : List β) (d : U.Nodup)
    (J : List α) (r : α→List β) (f : α→Rat) (g : β→Rat)
    (sub : ∀ a∈J,r a⊆U) :
    (U.map (fun x => g x*signed J r (fun a _ => f a) x)).sum =
      (J.map (fun a => ((r a).map fun y => g y*f a).sum)).sum := by
  have h := signed_receipt U d J r (fun a y => g y*f a) sub (fun _ => true)
  simp only [ite_true] at h
  rw [←h]
  exact congrArg List.sum (List.map_congr_left (fun x _ => (signed_factor J r f g x).symm))

end BHPT.AtomPrep.Tariff

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition
variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)
    (T : AnchorTags v g) (z : Fin v) (b : SourceFare F)

def baseFare : SourceFare F :=
  fun i x => T.base z*T.slot i z*b i x

noncomputable def directFare : SourceFare F :=
  fun i => Tariff.signed (D i).newOrder (D i).direct (fun x _ => baseFare T z b i x)

noncomputable def directFareRead : Scaffold.Coefficient F v :=
  fun i x y => (T.direct y z-1)*directFare D T z b i x


abbrev Active (F : Family g) := (i : Fin g)→Fin (F i).order→Bool

variable (label : (i : Fin g)→Fin (F i).order→Fin v) (vis : Active F)
    {w : Nat} {L : Fin g→Nat} (cost : D.Costed w v L)

def gate (z : Fin v) (live : Bool) (y : Fin v) :=
  if live then T.direct y z else 1

def maskedFare : SourceFare F := fun i x =>
  (((D i).direct x).map fun p => gate T z (vis i p) (label i p)).prod * baseFare T z b i x

def crossTerm : List Rat→Rat
  | [x,y] => (x-1)*(y-1)
  | _ => 0

def crossFee : SourceFare F := fun i x =>
  crossTerm (((D i).direct x).map fun p => gate T z (vis i p) (label i p))*baseFare T z b i x

def filterFare (f : Scaffold.Coefficient F v) (vis : Active F) : Scaffold.Coefficient F v :=
  fun i x y => if vis i x then f i x y else 0

private theorem expand_two {α : Type} (f : α→Rat) (P : List α) (small : P.length≤2)
    (r : Rat) :
    (P.map f).prod * r =
      r + ((P.map (fun p => (f p-1)*r)).sum) + crossTerm (P.map f)*r := by
  cases P with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,crossTerm]; grind
  | cons a P =>
    cases P with
    | nil => simp only [List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,List.sum_cons,List.sum_nil,crossTerm]; grind
    | cons c P =>
      have n : P=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small;omega)
      subst P
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        List.sum_cons,List.sum_nil,crossTerm]
      grind

def anchorBill (D : AtomDecomposition F K) (h : Scaffold.Coefficient F v)
    (label : (i : Fin g)→Fin (F i).order→Fin v) : Rat :=
  ((List.finRange g).map fun i => ((D i).anchors.map fun a => h i a (label i a)).sum).sum

include cost in
theorem direct_bill_exact :
    newBill D (maskedFare D T z b label vis)=
      newBill D (baseFare T z b)+anchorBill D (filterFare (directFareRead D T z b) vis) label+
      newBill D (crossFee D T z b label vis) := by
  rw [newBill,newBill,newBill,anchorBill,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have h := Tariff.signed_pay (D i).anchors (cost.anchors i) (D i).newOrder (D i).direct
      (baseFare T z b i) (fun p => gate T z (vis i p) (label i p)-1)
      (fun a _ _ m => cost.previous i a _ (List.mem_append_left _ m))
  have e (p : Fin (F i).order) : filterFare (directFareRead D T z b) vis i p (label i p) =
      (gate T z (vis i p) (label i p)-1)*directFare D T z b i p := by
    unfold filterFare directFareRead gate
    split
    · rfl
    rw [Rat.sub_self,Rat.zero_mul]
  simp only [e,directFare]
  rw [h,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have p := cost.short i x
  rw [AnchorTopology.earlier,List.length_append] at p
  exact expand_two (fun t => gate T z (vis i t) (label i t)) ((D i).direct x) (by omega) _

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
