module
public import BHPT.AtomDecompAPstart
public import BHPT.TerminalFrozenOrigins

@[expose] public section

/-! Immutable S-endpoint jobs. A real request is indexed by its
realized (parent host, guest) pair. Off the request list we use the
normalized uninformative law, *not* a zero row: the S endgame asks
for a positive normalized array on the full rectangular domain. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary TerminalMoments
variable {m v g : Nat}

structure TipPlan (m v g : Nat) where
  guest : Fin m→Fin g
  law : Fin m→EdgeLaw v

namespace TipPlan
variable (L : TipPlan m v g) (P : TerminalRoster m v g)

def uniform (v : Nat) : EdgeLaw v where
  first _ := 1
  second _ := 1
  joint _ := 1
  first_pos _ := by decide
  second_pos _ := by decide
  joint_nonneg _ := by decide
  row_sum _ := by rw [rat_sum_const,List.length_finRange]
  col_sum _ := by rw [rat_sum_const,List.length_finRange]
  first_sum := by rw [rat_sum_const,List.length_finRange,Rat.mul_one]
  second_sum := by rw [rat_sum_const,List.length_finRange,Rat.mul_one]

noncomputable def recover (q : Request v g) :=
  (P.decode q).elim (uniform v) L.law

def rows (i : Fin g) :=
  (List.finRange m).filter (fun u => decide (L.guest u=i))

def target (i : Fin g) (z : Fin v) :=
  ((L.rows i).map fun u => (L.law u).second z/(v:Rat)).sum

theorem target_nonneg (i : Fin g) (z : Fin v) : 0≤L.target i z :=
  sum_nonneg _ _ (fun u _ =>
    Rat.mul_nonneg (Rat.le_of_lt ((L.law u).second_pos z))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt)))))

theorem target_room {κ M : Rat} (cap : ∀ u,(L.law u).Envelope κ M)
    (i : Fin g) (z : Fin v) :
    L.target i z≤SSeat.unit v κ*((L.rows i).length:Rat) :=
  SSeat.bill_bound _ (fun u => (L.law u).second) _ (Nat.zero_lt_of_lt z.isLt)
    (fun u _ => ((cap u).right z).2)

theorem original (u) : L.recover P (P.request u)=L.law u := by
  rw [recover,P.decode_own]; rfl

theorem by_source (q : Request v g) :
    L.recover P q=uniform v ∨ ∃ u,L.recover P q=L.law u := by
  unfold recover
  cases P.decode q with
  | none => exact .inl rfl
  | some u => exact .inr ⟨u,rfl⟩

noncomputable def leaf (q : Request v g) := (L.recover P q).second

theorem slot_target (same : P.guest=L.guest) (i : Fin g) (z : Fin v) :
    slotTarget P.queue (L.leaf P) i z=L.target i z := by
  rw [slotTarget,TerminalRoster.queue,List.filter_map,List.map_map]
  change (((List.finRange m).filter (fun u => decide (P.guest u=i))).map
    (fun u => (L.recover P (P.request u)).second z/(v:Rat))).sum=_
  simp only [same,L.original,target,rows]

end TipPlan
end BHPT.AtomPrep.PinMerge
