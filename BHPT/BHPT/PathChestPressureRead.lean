module
public import BHPT.PathChestPressureWords

@[expose] public section

/-! Exact sum replacement for the fourteen directed physical witnesses.
The two possible traversals count separately, even on a diagonal. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

private theorem tally_and_one (p : Prop) (a b : Bool) :
    tally (p ∧ a=b) = tally p * one a b := by
  by_cases h : p <;> by_cases k : a=b <;> simp [tally,one,indicator,h,k]

private theorem tally_and_two (p : Prop) (a b c d : Bool) :
    tally (p ∧ a=c ∧ b=d) = tally p * two a b c d := by
  by_cases h : p <;> by_cases k : a=c <;> by_cases q : b=d <;> simp [tally,two,indicator,h,k,q]

private theorem seven_sum (f : Fin 7 → Rat) :
    ((List.finRange 7).map f).sum = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [show List.finRange 7=[0,1,2,3,4,5,6] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

private theorem tally_false : tally False=0 := by simp [tally]

variable {v g : Nat} {H : Graph v} (J : Piece H g 6)

private theorem pins_two (x y : Fin v) :
    ((List.finRange 7).map fun i => pinEntry J i x y).sum =
      tally (maskPair J 0 x y) + tally (maskPair J 6 x y) := by
  rw [seven_sum]
  simp +decide [pinEntry,outsideE,tally_false,Rat.zero_add]

private theorem core_five (x y : Fin v) :
    ((List.finRange 7).map fun i => coreEntry J i x y).sum =
      tally (maskPair J 1 x y) + (tally (maskPair J 2 x y) + (tally (maskPair J 3 x y) +
        (tally (maskPair J 4 x y) + tally (maskPair J 5 x y)))) := by
  rw [seven_sum]
  simp +decide [coreEntry,outsideE,tally_false,Rat.zero_add,Rat.add_zero]

private theorem drift_two (d : Rat) (x y : Fin v) :
    ((List.finRange 7).map fun i => neighborEntry J d i x y).sum =
      (tally (maskPair J 1 x y ∧ H.Adj x J.start) - d*tally (maskPair J 1 x y)) +
      (tally (maskPair J 5 x y ∧ H.Adj y J.stop) - d*tally (maskPair J 5 x y)) := by
  rw [seven_sum]
  simp +decide [neighborEntry,nearE,tally_false,maskPair,edgeAllowed,and_assoc] <;> grind only

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t) (a : Fin t) (x y : Fin (hostOrder b))

def originPiece : Piece G m 6 := E.roster.job a

private theorem interior_position (i : Fin 6) :
    x∈(originPiece E a).pool (Piece.inside i) ↔
      E.free (E.origin a).1 x=true ∧ E.side x=(E.word a).bit (Piece.inside i) := by
  change x∈(originPiece E a : Piece G m 6).pool _ ↔ _
  rw [Piece.pool_inside]
  exact and_congr_right fun _ => beq_iff_eq

theorem physical_pin_read :
    ((List.finRange 7).map fun i => pinEntry (originPiece E a) i x y).sum =
       (frameAt E a x y).pins (E.word a) := by
  rw [pins_two]
  have old0 : x∈(originPiece E a : Piece G m 6).pool 0 ↔ x=E.start a := by
    rw [Piece.pool_start]; exact List.mem_singleton
  have old7 : y∈(originPiece E a : Piece G m 6).pool (Fin.last 7) ↔ y=E.stop a := by
    rw [Piece.pool_stop]; exact List.mem_singleton
  change tally (x∈(originPiece E a).pool 0 ∧ y∈(originPiece E a).pool (Piece.inside 0)) +
      tally (x∈(originPiece E a).pool (Piece.inside 5) ∧ y∈(originPiece E a).pool (Fin.last 7)) = _
  rw [old0,old7,interior_position E a y 0,interior_position E a x 5]
  unfold pins
  rw [←tally_and_one,←tally_and_one]
  congr 2 <;> apply propext <;> simp only [frameAt] <;>
    first | exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
          | exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

private theorem interior_pair (i : Fin 5) :
    maskPair (originPiece E a) i.succ.castSucc x y ↔
      (frameAt E a x y).bothFree ∧
      E.side x=(E.word a).bit (Piece.inside i.castSucc) ∧
      E.side y=(E.word a).bit (Piece.inside i.succ) := by
  change (x∈(originPiece E a).pool (Piece.inside i.castSucc) ∧
      y∈(originPiece E a).pool (Piece.inside i.succ)) ↔ _
  rw [interior_position,interior_position]
  exact ⟨fun z => ⟨⟨z.1.1,z.2.1⟩,z.1.2,z.2.2⟩,fun z => ⟨⟨z.1.1,z.2.1⟩,z.1.2,z.2.2⟩⟩

private theorem interior_pair_count (i : Fin 5) :
    tally (maskPair (originPiece E a) i.succ.castSucc x y) =
       tally (frameAt E a x y).bothFree *
          two (E.side x) (E.side y) ((E.word a).bit (Piece.inside i.castSucc))
            ((E.word a).bit (Piece.inside i.succ)) := by
  rw [interior_pair,tally_and_two]

theorem physical_core_read :
    ((List.finRange 7).map fun i => coreEntry (originPiece E a) i x y).sum =
       (frameAt E a x y).core (E.word a) := by
  rw [core_five]
  let f := frameAt E a x y
  let W := E.word a
  have k1 : tally (maskPair (originPiece E a) 1 x y) =
      tally f.bothFree * two f.first f.second W.a1 W.a2 := interior_pair_count E a x y 0
  have k2 : tally (maskPair (originPiece E a) 2 x y) =
      tally f.bothFree * two f.first f.second W.a2 W.a3 := interior_pair_count E a x y 1
  have k3 : tally (maskPair (originPiece E a) 3 x y) =
      tally f.bothFree * two f.first f.second W.a3 W.a4 := interior_pair_count E a x y 2
  have k4 : tally (maskPair (originPiece E a) 4 x y) =
      tally f.bothFree * two f.first f.second W.a4 W.a5 := interior_pair_count E a x y 3
  have k5 : tally (maskPair (originPiece E a) 5 x y) =
      tally f.bothFree * two f.first f.second W.a5 W.a6 := interior_pair_count E a x y 4
  rw [k1,k2,k3,k4,k5]
  change _ = f.core W
  unfold core insideFive
  grind only

private theorem interior_hit (i : Fin 5) (p : Prop) :
    tally (maskPair (originPiece E a) i.succ.castSucc x y ∧ p) =
       tally ((frameAt E a x y).bothFree ∧ p) *
          two (E.side x) (E.side y) ((E.word a).bit (Piece.inside i.castSucc))
            ((E.word a).bit (Piece.inside i.succ)) := by
  rw [interior_pair,←tally_and_two]
  congr 1
  exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem physical_drift_read (d : Rat) :
    ((List.finRange 7).map fun i => neighborEntry (originPiece E a) d i x y).sum =
       (frameAt E a x y).drift d (E.word a) := by
  rw [drift_two]
  let f := frameAt E a x y
  let W := E.word a
  have k1 : tally (maskPair (originPiece E a) 1 x y) =
      tally f.bothFree * two f.first f.second W.a1 W.a2 := interior_pair_count E a x y 0
  have k5 : tally (maskPair (originPiece E a) 5 x y) =
      tally f.bothFree * two f.first f.second W.a5 W.a6 := interior_pair_count E a x y 4
  have h1 : tally (maskPair (originPiece E a) 1 x y ∧ G.Adj x (originPiece E a).start) =
      tally (f.bothFree ∧ f.firstHit) * two f.first f.second W.a1 W.a2 :=
    interior_hit E a x y 0 f.firstHit
  have h5 : tally (maskPair (originPiece E a) 5 x y ∧ G.Adj y (originPiece E a).stop) =
      tally (f.bothFree ∧ f.secondHit) * two f.first f.second W.a5 W.a6 :=
    interior_hit E a x y 4 f.secondHit
  rw [k1,k5,h1,h5]
  change _ = f.drift d W
  unfold drift adjError
  grind only

def perWords (e : Edge (hostOrder b)) (f : RoleFrame → SevenWord → Rat)
    (W : Fin t → SevenWord) := ((List.finRange t).map fun i => wholeAt E e f i (W i)).sum

private theorem role_read (e : Edge (hostOrder b)) (r : RoleEval G m)
    (f : RoleFrame → SevenWord → Rat)
    (p : ∀ a x y, ((List.finRange 7).map fun i => r (originPiece E a) i x y).sum =
       f (frameAt E a x y) (E.word a)) :
    countRoles E e r = perWords E e f E.word := by
  unfold countRoles perWords
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change ((List.finRange 7).map fun j => bothAt (originPiece E i) r j e).sum = _
  unfold bothAt wholeAt
  rw [rat_sum_map_add,p,p]

theorem pin_role_read (e : Edge (hostOrder b)) :
    pinTotal E e = perWords E e pins E.word := role_read E e _ _ (physical_pin_read E)

theorem core_role_read (e : Edge (hostOrder b)) :
    coreTotal E e = perWords E e core E.word := role_read E e _ _ (physical_core_read E)

theorem drift_role_read (d : Rat) (e : Edge (hostOrder b)) :
    neighborDrift E d e = perWords E e (fun f => f.drift d) E.word :=
  role_read E e _ _ (fun i x y => physical_drift_read E i x y d)

end BHPT.PathCase.StageG
