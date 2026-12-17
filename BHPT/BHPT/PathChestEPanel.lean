module
public import BHPT.PathChestEProduct

@[expose] public section

/-! An order-eight test on the original frozen graph and a uniform
retention estimate on every *visible* wire suffice for the menu
forecast. Any already-satisfied task or frozen mask has wire weight
one. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Nibble Engine Wire
variable {b j m n : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j×Fin b)} {V : Fin j→List (Fin (hostOrder b))}
  {owner : Fin j→Option (Fin m)} {q : BulkSite (hostOrder b) m n→Rat}
  {f k d : Literal b j → Rat} {z u e : Rat}

def observedRate (L : SideLayout b) (owner : Fin j→Option (Fin m))
    (q : BulkSite (hostOrder b) m n→Rat) (i : Fin b) (x : Literal b j) :=
  value q i (tap L owner n x)

theorem panel_transport (S : Fin n→AtomTemplate (hostOrder b) m)
    (tr : tracks L G A V f z) (hu : ∀ x,0≤k x ∧ k x≤1)
    (pt : ∀ i x,beforeBit L G A V x i=true →
      (0≤observedRate L owner q i x ∧ observedRate L owner q i x≤1) ∧
      Near (observedRate L owner q i x) (k x) e)
    (z0 : 0≤z) (e0 : 0≤e)
    (w : List (Literal b j)) (req : Required w) :
    Near ((panel S L owner G A V w).score q)
      (predict (fun x => k x*f x) w) ((b:Rat)*(8*e)+z) := by
  let X := (List.finRange b).filter (condition (w.map (beforeBit L G A V)))
  let Z := w.map (tap L owner n)
  have one (i : Fin b) (mem : i∈X) :
      Near ((term Z i).map q).prod (w.map k).prod (8*e) := by
    have inc := List.all_eq_true.mp (List.mem_filter.mp mem).2
    rw [readFactors]
    unfold Z
    rw [List.map_map]
    apply (panel_product _ e0 _).grow
    · simpa only [Rat.natCast_ofNat] using Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr req.limit) e0
    intro x hx
    have r := pt i x (inc _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    exact ⟨r.1,hu x,r.2⟩
  have len : X.length ≤ b := Nat.le_trans (List.length_filter_le ..)
    (by rw [List.length_finRange];exact Nat.le_refl _)
  have score := dense_near X (fun i => ((term Z i).map q).prod) one
    (Rat.natCast_le_natCast.mpr len) (Rat.mul_nonneg (by decide) e0)
  have u := product_unit_interval w (f:=k) (fun x _ => hu x)
  have tr' := (tr w req).scale u.1
  have pp := Rat.mul_le_mul_of_nonneg_right u.2 z0
  rw [Rat.one_mul] at pp
  rw [beforeCount,List.countP_eq_length_filter,price_retained] at tr'
  unfold panel BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  exact score.combine (tr'.grow pp)

theorem panel_target_bound (S : Fin n→AtomTemplate (hostOrder b) m)
    (tr : tracks L G A V f z) (hu : ∀ x,0≤k x ∧ k x≤1)
    (pt : ∀ i x,beforeBit L G A V x i=true →
      (0≤observedRate L owner q i x ∧ observedRate L owner q i x≤1) ∧
      Near (observedRate L owner q i x) (k x) e)
    (variation : Variation (fun x => k x*f x) d u)
    (z0 : 0≤z) (e0 : 0≤e) (u0 : 0≤u) (b0 : 0<b) {z' Δ : Rat}
    (budget : (b:Rat)*(8*e)+z+8*u ≤ z'-Δ*(hostOrder b:Rat)) :
    PanelTarget S L owner G A V q d z' Δ := by
  intro w req
  have r := panel_transport S tr hu pt z0 e0 w req
  have len := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr req.limit) u0
  rw [Rat.natCast_ofNat] at len
  exact (r.combine ((variation.shift u0 b0 w).grow len)).grow budget

end BHPT.PathCase.StageG
