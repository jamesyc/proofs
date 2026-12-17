module
public import BHPT.PathProgramBRates

@[expose] public section

namespace BHPT.PathCase.RawThin
open BHPT.SmallCore BHPT.Coins BHPT.Nibble BHPT.AtomPrep BHPT.AtomPrep.PinMerge Engine StageG StageG.CPanel
variable {v g c : Nat}
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}
  {L' : LeafRoster v g} {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
  {d η : Rat} {w : Fin g→Rat}


variable {J₀ J₁ J₂ J : List (Fin g)} {n₀ : J₀.Nodup} {n₁ : J₁.Nodup} {n₂ : J₂.Nodup}
    {nJ : J.Nodup} {ξ : Rat} {A : Graph v} {M : Fin g→Fin v→Bool}

/-- Absolute errors after parity spending, still on all original host labels. -/
structure BMarket (A : Graph v) (M : Fin g→Fin v→Bool)
    (J₀ J₁ J₂ : List (Fin g)) (d : Rat) (w : Fin g→Rat) (ξ : Rat) : Prop where
  rate : 0≤d ∧ d≤1
  unit : ∀ i,0≤w i ∧ w i≤1
  graph : ∀ Y : List (Fin v),Y.Nodup→Y.length≤8→
    Near ((PathMenu.eligible (k:=0) A (fun _ _=>true) 0 Y).length:Rat)
      (d^Y.length*(v:Rat)) ξ
  guest : ∀ i,∀ Y : List (Fin v),Y.Nodup→Y.length≤8→
    Near ((PathMenu.eligible (k:=0) A (fun _=>M i) 0 Y).length:Rat)
      (w i*d^Y.length*(v:Rat)) ξ
  cross : ∀ i j,i≠j→∀ o,
    Near ((PathMenu.eligible (k:=0) A (fun _ x=>M i x && M j x) 0 [o]).length:Rat)
      (((d*(v:Rat))*w i)*w j) ξ
  roster : ∀ I : List (Fin g), (I=J₀ ∨ I=J₁ ∨ I=J₂) → I.length≤v →
    ∀ u, (∀ i∈I,w i=u) → ∀ Y : List (Fin v), Y.Nodup→Y.length≤8→
    Near (I.countP (fun i=>Y.all (M i)):Rat) (u^Y.length*(I.length:Rat)) ξ

theorem BPrices.market
    {h : P3Outer L excluded (fullRawMenu J₀ J₁ J₂ n₀ n₁ n₂ J nJ) P X δ p ρ s k}
    {R : LeafRoster.BReceipt (L:=L') (H:=H) pnd PC f}
    (F : BPrices h R d w η) (a : Rat) (rates : ∀ i,s i=w i+a) :
    BMarket R.residual R.free J₀ J₁ J₂ d w F.fee := by
  refine ⟨F.p1,F.s1,?_,?_,?_,?_⟩
  · intro Y n l
    have m := intro_row_mem J₀ J₁ J₂ n₀ n₁ n₂ Y n l (a:=.neighbors (RawStar.bare Y n))
      (List.mem_cons_self)
    have e := F.star _ (List.mem_append_right _ m) (by simp only [RawStar.bare,List.length_nil];omega)
    rw [RawStar.single_or_pair_menu _ _ _ (fun _=>true) (by simp [RawStar.bare])] at e
    simpa [RawStar.bare] using e
  · intro i Y n l
    have m : RawQuery.neighbors (RawStar.room i Y n)∈introMenu J₀ J₁ J₂ n₀ n₁ n₂ := by
      apply intro_row_mem J₀ J₁ J₂ n₀ n₁ n₂ Y n l
      simp [introRow]
    have e := F.star _ (List.mem_append_right _ m) (by simp only [RawStar.room,List.length_cons,List.length_nil];omega)
    rw [RawStar.room_reads] at e
    simpa only [RawStar.room,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      prescribedWeight,Rat.mul_one,Rat.mul_comm (d^Y.length)] using e
  · intro i j ne o
    have m := path_raw_B_mem (v:=v) J J₂ nJ n₂ (preB_pair J J₂ nJ n₂ o i j ne)
    have e := F.star _ (List.mem_append_left _ (List.mem_append_left _ m)) (show 1+2≤9 by decide)
    rw [RawStar.codegree_reads] at e
    simp only [RawStar.codegree,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,prescribedWeight,Rat.mul_one,Nat.zero_add,Rat.pow_one] at e
    rw [Rat.mul_assoc d (w i*w j), Rat.mul_comm (w i*w j), ←Rat.mul_assoc,←Rat.mul_assoc] at e
    exact e
  · intro I lab card u eq Y nd len
    have ni : I.Nodup := by rcases lab with rfl|rfl|rfl <;> assumption
    refine F.columns I ni card Y nd len ?_ (t:=u+a) (fun i m=>by rw [rates,eq i m]) eq
    apply List.mem_append_right
    apply intro_row_mem J₀ J₁ J₂ n₀ n₁ n₂ Y nd len
    rcases lab with rfl|rfl|rfl <;> simp [introRow]


namespace BMarket
theorem weaken (T : BMarket A M J₀ J₁ J₂ d w ξ) {z : Rat} (small : ξ≤z) :
    BMarket A M J₀ J₁ J₂ d w z :=
  ⟨T.rate,T.unit,fun Y nd l=>(T.graph Y nd l).grow small,fun i Y nd l=>(T.guest i Y nd l).grow small,
    fun i j ne o=>(T.cross i j ne o).grow small,
    fun I lab card u eq Y nd len=>(T.roster I lab card u eq Y nd len).grow small⟩

theorem degree (T : BMarket A M J₀ J₁ J₂ d w ξ) (o : Fin v) :
    Near (A.degree o:Rat) (d*(v:Rat)) ξ := by
  have h := T.graph [o] (by simp) (by simp)
  rw [←RawStar.degree_count o A M,RawStar.single_or_pair_menu _ _ _ (fun _=>true) (by simp [RawStar.degree])]
  simpa [RawStar.degree] using h

variable {b : Nat} {A' : Graph (hostOrder b)} {M' : Fin g→Fin (hostOrder b)→Bool}
    {w' : Fin g→Rat}
theorem bare (T : BMarket A' M' J₀ J₁ J₂ d w' ξ) (o : Fin (hostOrder b)) :
    Marginal (oddPalette o) o A' d (ξ+1) full 1 := by
  refine active_marginal o _ (by decide +kernel) T.rate ?_
  intro Y nd len _
  rw [List.countP_eq_length_filter,Rat.one_mul]
  exact T.graph Y nd len

theorem column (T : BMarket A' M' J₀ J₁ J₂ d w' ξ) (i : Fin g) (o : Fin (hostOrder b)) :
    Marginal (oddPalette o) o A' d (ξ+1) (M' i) (w' i) := by
  refine active_marginal o _ (T.unit i) T.rate ?_
  intro Y nd len _
  rw [List.countP_eq_length_filter]
  exact T.guest i Y nd len

end BMarket
end BHPT.PathCase.RawThin
