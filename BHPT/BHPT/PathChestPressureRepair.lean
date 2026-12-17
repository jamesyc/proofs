module
public import BHPT.PathChestPressureOutcome

@[expose] public section

/-! The original-word exact repair leaves both sparse pins and the
signed adjacency tally unchanged. The aggregate masked interior
error grows by at most four per flip, independent of guest counts. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

theorem core_one_flip (R : RoleFrame) (W : SevenWord) : Near (R.core W.flip) (R.core W) 2 := by
  have h := two_range R.first R.second W.a2 W.a3
  have k := two_range R.first R.second W.a3 W.a4
  have p := two_range R.first R.second W.a2 (!W.a3)
  have q := two_range R.first R.second (!W.a3) W.a4
  unfold core tally insideFive SevenWord.flip
  dsimp only
  split <;> constructor <;> grind only

private theorem flagged_near {α : Type} (L : List α) (P : α → Bool)
    (f g : α → Rat) (r : Rat)
    (on : ∀ i∈L,P i=true→Near (f i) (g i) r)
    (off : ∀ i∈L,P i=false→f i=g i) :
    Near (L.map f).sum (L.map g).sum (((L.filter P).length:Rat)*r) := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul]
    exact Near.refl _
  | cons a L ih =>
    obtain ⟨hu,hl⟩ := ih (fun i m => on i (List.mem_cons_of_mem _ m))
      (fun i m => off i (List.mem_cons_of_mem _ m))
    cases h : P a
    · rw [List.filter_cons_of_neg (by simp [h]),List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons,off a (List.mem_cons_self ..) h]
      constructor <;> grind only
    · obtain ⟨u,v⟩ := on a (List.mem_cons_self ..) h
      rw [List.filter_cons_of_pos h,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,
        List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      constructor <;> grind only

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  (e : Edge (hostOrder b))
  {T : SwitchTape t m} {a c : Int} {r k : Nat} (R : T.Repair a c r k)

theorem repair_untouched (f : RoleFrame → SevenWord → Rat)
    (same : ∀ x W,f x W.flip=f x W) :
    perWords E e f (T.repaired R).word = perWords E e f T.word := by
  unfold perWords
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i∈R.flipped <;>
    simp [wholeAt,SwitchTape.repaired,SwitchTape.fixedWord,h,same]

theorem core_repair_budget :
    Near (perWords E e core (T.repaired R).word) (perWords E e core T.word) ((r:Rat)*4) := by
  let p (i : Fin t) := decide (i∈R.flipped)
  have perm : ((List.finRange t).filter p).Perm R.flipped :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) R.once).mpr
      (fun i => by simp [p])
  apply Near.grow (r:=(((List.finRange t).filter p).length:Rat)*4)
  · apply flagged_near (List.finRange t) p
    · intro i _ h
      have m := of_decide_eq_true h
      obtain ⟨l,u⟩ := core_one_flip (frameAt E i e.low e.high) (T.word i)
      obtain ⟨v,w⟩ := core_one_flip (frameAt E i e.high e.low) (T.word i)
      simp only [wholeAt,SwitchTape.repaired,SwitchTape.fixedWord,m,ite_true]
      constructor <;> grind only
    · intro i _ h
      have n : i∉R.flipped := of_decide_eq_false h
      simp only [SwitchTape.repaired,SwitchTape.fixedWord,n,ite_false]
  · rw [perm.length_eq]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr R.total) (by decide)

end BHPT.PathCase.StageG
