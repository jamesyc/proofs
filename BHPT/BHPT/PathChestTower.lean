module
public import BHPT.PathChestRegular

@[expose] public section

/-! A finite nested family with an explicit bottom interval. We
index all roles by the same physical set at each stage. This is
legitimate because the tests themselves enforce distinct physical
centres, and the absorber only needs distinct *role-sites*. -/

namespace BHPT.PathCase.Engine
variable {b a m t : Nat} {E : ArcStock b} {M I O V : List (Fin b)} {p d : Rat}

structure Layer (E : ArcStock b) (a m : Nat) (p d : Rat)
    (M I O : List (Fin b)) : Prop where
  simple : M.Nodup
  step : Fraction E a M I O
  ample : m ≤ I.length
  inner : Regular E M I p d
  outer : Regular E M O p d

/-- The final index V is fixed throughout the tower. -/
inductive Tower (E : ArcStock b) (a m : Nat) (p d : Rat) :
    List (Fin b) → List (Fin b) → Prop where
  | bottom (M : List (Fin b)) (nd : M.Nodup)
      (lo : m ≤ M.length) (hi : M.length < 2*a*m) : Tower E a m p d M M
  | more {M I O V : List (Fin b)} (q : Layer E a m p d M I O) (tail : Tower E a m p d I V) :
      Tower E a m p d M V

theorem Tower.last (w : Tower E a m p d M V) :
    V ⊆ M ∧ V.Nodup ∧ m ≤ V.length ∧ V.length < 2*a*m := by
  induction w with
  | bottom _ nd lo hi => exact ⟨fun _ h => h,nd,lo,hi⟩
  | more q _ ih => exact ⟨List.Subset.trans ih.1 q.step.sub,ih.2⟩

def bottomOrder (a t : Nat) := 2^(1024*a+t)

theorem bottom_big (a t : Nat) : shrinkCut a ≤ bottomOrder a t :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem bottom_pos (a t : Nat) : 0 < bottomOrder a t :=
  Nat.pow_pos (by decide : 0 < 2)

theorem bottom_error {u : Nat} (ht : 2 ≤ t) (min : bottomOrder a t ≤ u) :
    0 < toll u ∧ toll u ≤ (t:Rat)⁻¹ := by
  have un := Nat.lt_of_lt_of_le (bottom_pos a t) min
  have w := (Nat.le_log2 (Nat.ne_of_gt un)).mpr min
  exact toll_limit (by omega) (by omega)

theorem tolerance (ht : 2 ≤ t) : 0 ≤ (t:Rat)⁻¹ ∧ (t:Rat)⁻¹ ≤ 1/2 := by
  have u := Rat.natCast_le_natCast.mpr ht
  have h : 0 < (t:Rat) := Rat.natCast_pos.mpr (by omega)
  exact ⟨Rat.le_of_lt (Rat.inv_pos.mpr h),by rw [Rat.div_def,Rat.one_mul];exact inv_less (by decide : (0:Rat) < 2) u⟩

theorem next_layer (ha : 4 ≤ a) (ht : 2 ≤ t) (min : bottomOrder a t ≤ m)
    (hp : 0 ≤ p ∧ p ≤ 1)
    (nd : M.Nodup) (more : 2*a*m ≤ M.length)
    (base : Regular E M M p ((t:Rat)⁻¹ + toll M.length)) :
    ∃ I O, Layer E a m p (2*(t:Rat)⁻¹) M I O ∧
      Regular E I I p ((t:Rat)⁻¹ + toll I.length) := by
  have big : shrinkCut a ≤ M.length := Nat.le_trans (bottom_big a t)
    (Nat.le_trans min (Nat.le_trans (Nat.le_mul_of_pos_left m (show 0 < 2*a by omega)) more))
  obtain ⟨I,O,g⟩ := select_fraction E (show 1 ≤ a by omega) M nd big
  have lo := Nat.le_of_mul_le_mul_left (Nat.le_trans more g.ratio) (show 0 < 2*a by omega)
  have bt := Nat.le_trans min lo
  have w := bottom_error ht bt
  have pos := (dyadic_index (by omega : 1 ≤ a) (Nat.le_trans (bottom_big _ _) bt)).2.1
  have step := g.parent_step ha big (by omega) hp (tolerance ht) base
  have enough : (t:Rat)⁻¹ + toll I.length ≤ 2*(t:Rat)⁻¹ := by
    have x := w.2; grind
  exact ⟨I,O,⟨nd,g,lo,step.1.weaken enough,step.2.weaken enough⟩,
    step.1.restrict g.sub⟩

theorem extend_tower (ha : 4 ≤ a) (ht : 2 ≤ t) (min : bottomOrder a t ≤ m)
    (hp : 0 ≤ p ∧ p ≤ 1) (M : List (Fin b))
    (nd : M.Nodup) (ample : m ≤ M.length)
    (base : Regular E M M p ((t:Rat)⁻¹ + toll M.length)) :
    ∃ V, Tower E a m p (2*(t:Rat)⁻¹) M V := by
  induction M using (measure (fun L : List (Fin b) => L.length)).wf.induction with
  | h M ih =>
    by_cases last : M.length < 2*a*m
    · exact ⟨M,.bottom _ nd ample last⟩
    · obtain ⟨I,O,L,q⟩ := next_layer ha ht min hp nd (Nat.le_of_not_gt last) base
      have h0 := Nat.lt_of_lt_of_le (bottom_pos _ _) (Nat.le_trans min ample)
      obtain ⟨V,w⟩ := ih I (L.step.small ha h0) (L.step.prepare nd).1 L.ample q
      exact ⟨V,.more L w⟩

theorem build_tower (ha : 4 ≤ a) (ht : 2 ≤ t) (min : bottomOrder a t ≤ m)
    (hp : 0 ≤ p ∧ p ≤ 1)
    (nd : M.Nodup) (big : 2*a*m ≤ M.length)
    (base : Regular E M M p (t:Rat)⁻¹) :
    ∃ I O V, Layer E a m p (2*(t:Rat)⁻¹) M I O ∧
      Tower E a m p (2*(t:Rat)⁻¹) I V := by
  have h := (bottom_error ht (Nat.le_trans min (Nat.le_trans
    (Nat.le_mul_of_pos_left m (show 0 < 2*a by omega)) big))).1
  have budget : (t:Rat)⁻¹ ≤ (t:Rat)⁻¹ + toll M.length := by grind
  obtain ⟨I,O,L,q⟩ := next_layer ha ht min hp nd big (base.weaken budget)
  obtain ⟨V,v⟩ := extend_tower ha ht min hp I (L.step.prepare nd).1 L.ample q
  exact ⟨I,O,V,L,v⟩

end BHPT.PathCase.Engine
