module
public import BHPT.PathCHostLong

@[expose] public section

/-! The literal J2 request endpoints and their Stage C deletion invoice. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

def sevenPins (E : EBook I G t) (s : Fin m) :=
  (jobsAt E s).flatMap (fun a => [E.start a, E.stop a])

theorem mem_sevenPins (E : EBook I G t) (s : Fin m) (x : V) :
    x∈sevenPins E s ↔ anchorGate E s x=true := by
  simp [sevenPins,anchorGate, atEnd, Bool.or_eq_true]

theorem count_sevenPins (E : EBook I G t) (s : Fin m) (p : V→Bool) :
    (sevenPins E s).countP p =
      ((jobsAt E s).map fun a =>
        (if p (E.start a) then 1 else 0)+(if p (E.stop a) then 1 else 0)).sum := by
  unfold sevenPins
  generalize jobsAt E s = J
  induction J with
  | nil => rfl
  | cons a J ih =>
    simp only [List.flatMap_cons,List.countP_append,ih,List.map_cons,List.sum_cons]
    simp [List.countP_cons,Nat.add_comm]

theorem len_sevenPins (E : EBook I G t) (s : Fin m) :
    (sevenPins E s).length = 2*(jobsAt E s).length := by
  rw [←List.countP_true, count_sevenPins]
  simp only [ite_true]
  rw [DegreeLedger.sum_map_const]

private theorem tally_adj {x y : V} (G : Graph (hostOrder b)) :
    tally (G.Adj x y) = ((if AdjBit G x y then 1 else 0 : Nat):Rat) := by
  by_cases e : G.Adj x y
  · have h := (adjBit_true G _ _).mpr e
    simp [tally,e,h]
  · have h : AdjBit G x y = false := Bool.eq_false_iff.mpr (fun h => e ((adjBit_true G _ _).mp h))
    simp [tally,e,h]

theorem seven_hits (E : EBook I G t) (s : Fin m) (x : V) :
    guestHits E s x = ((sevenPins E s).countP (AdjBit G x):Rat) := by
  rw [count_sevenPins]
  unfold guestHits
  induction jobsAt E s with
  | nil => simp
  | cons a J ih =>
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add,←ih]
    change (tally (G.Adj x (E.start a)) + tally (G.Adj x (E.stop a))) + _ = _
    rw [tally_adj G,tally_adj G]

/-- Per-row edit receipt on the original pins. Each physical occurrence
is retained or paid, with deletion multiplicity, not just set inclusion. -/
structure SevenPinEdit (E : EBook I G t) (pins drop : Fin m → List V)
    (s : Fin m) : Prop where
  rawSimple : (pins s).Nodup
  exact : (pins s).Perm (sevenPins E s ++ drop s)

theorem SevenPinEdit.keep {E : EBook I G t} {pins drop : Fin m → List V} {s : Fin m}
    (T : SevenPinEdit E pins drop s) (x : V) : x∈sevenPins E s → x∈pins s :=
  fun h => T.exact.mem_iff.mpr (List.mem_append_left _ h)

theorem SevenPinEdit.loss {E : EBook I G t} {pins drop : Fin m → List V} {s : Fin m}
    (T : SevenPinEdit E pins drop s) (x : V) : x∈pins s → x∉sevenPins E s → x∈drop s := by
  intro prior absent
  exact (List.mem_append.mp (T.exact.mem_iff.mp prior)).resolve_left absent

theorem SevenPinEdit.hits {E : EBook I G t} {H : Graph (hostOrder b)} {o : V}
    {pins drop : Fin m → List V} {s : Fin m} (T : SevenPinEdit E pins drop s)
    {r : Nat} {x : V} (damage : Damage o H G r) (active : x≠o)
    {ξ d : Rat} (d0 : 0≤d ∧ d≤1)
    (raw : Near ((pins s).countP (AdjBit H x):Rat) (d*((pins s).length:Rat)) ξ) :
    Near (guestHits E s x) (2*d*((jobsAt E s).length:Rat)) ((r:Rat)+ξ+((drop s).length:Rat)) := by
  have move := cost _ _ _ (Nat.le_trans (subedits T.rawSimple _ _) (damage x active))
  have h := move.combine raw
  have counts := T.exact.countP_eq (p:=AdjBit G x)
  rw [List.countP_append] at counts
  have len := T.exact.length_eq
  rw [List.length_append,len_sevenPins] at len
  rw [counts,Rat.natCast_add, len,Rat.natCast_add,Rat.natCast_mul] at h
  rw [seven_hits]
  have top := Rat.mul_le_mul_of_nonneg_right d0.2 (Rat.natCast_nonneg (a:=(drop s).length))
  rw [Rat.one_mul] at top
  have bottom := Rat.mul_nonneg d0.1 (Rat.natCast_nonneg (a:=(drop s).length))
  have p0 := Rat.natCast_nonneg (a:=(drop s).countP (AdjBit G x))
  have p1 : ((drop s).countP (AdjBit G x):Rat)≤((drop s).length:Rat) :=
    Rat.natCast_le_natCast.mpr List.countP_le_length
  obtain ⟨u,l⟩ := h
  rw [Rat.mul_add] at u l
  constructor <;> grind only

end BHPT.PathCase.StageG.CPanel
