module
public import BHPT.SmallCoreSelectedMarchScales
public import BHPT.SmallCoreSelectedPaidScope

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "V" => (P.family Z A)
local notation "C" => (SelectedInputFamily.cells Z A)

theorem prices : (V).Prices Z A :=
  (V).prices_of_order Z A (P.primitive_order Z A) P.safe P.price

theorem ambient_scope : ∀ e∈(A.peelPaid++(List.finRange K).flatMap
    (fun i=>((V).row i).earlier.bill)),onPanel Z.exceptionalLabels e := by
  intro e h
  rcases List.mem_append.mp h with old|new
  · have a := (A.peel.debit_spec (List.nodup_append.mp Z.exception_separate).1 e).mp old
    exact ⟨a.1,a.2.1⟩
  obtain ⟨i,_,em⟩ := List.mem_flatMap.mp new
  have a := (P.reading Z A i).aux_bill_scope Z A e em
  have sub : A.U++Z.exceptionPassive⊆Z.exceptionalLabels := fun _ h =>
    (List.mem_append.mp h).elim (fun q=>List.mem_append_left _ (A.peel.remain q))
      (List.mem_append_right _)
  exact ⟨sub a.1,sub a.2⟩

variable {k : Nat} (B : Z.AuxPrefixBook A.M A.pre A.peelPaid) (I : Z.SpreadStart A B k)
include I in
theorem geometry :
    ∃ (kind : ∀ i : Fin K,Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3) (μ : Nat),
      let H := (V).roster Z A kind
      H.HeavyInitialGeometry Z K A.U Z.restLabels C (10^33) μ ((V).heavyBook Z A) ((V).heavyIds Z A) ∧
      (∀ c,K*μ≤3*cellCharge c (H.schedule Z ((V).heavyIds Z A))+27*K) ∧
      (∀ i∈(V).heavyIds Z A,∀ a b,a≠b→cellCharge a (H.rowSchedule Z i)+cellCharge b (H.rowSchedule Z i)≤6800*K) :=
  (V).initial_geometry Z A (P.prices Z A) I.shape (Z.actual_deep_roster A.peel I.scale I.ok
    (by have h:=I.shape;intro e;rw [e,List.length_nil] at h;omega) I.shape)
end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
