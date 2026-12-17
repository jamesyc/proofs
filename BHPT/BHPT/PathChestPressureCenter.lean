module
public import BHPT.PathChestPressureChamber

@[expose] public section

/-! The original menu's exact residual stocks determine the centre of
each pointwise band. This avoids replacing the old graph density and
the two residual block densities by a common asymptotic density.
No division by a tiny colour-imbalance is used. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

def bankEdges (k : Option Bool) := G.edges.filter fun e => decide (bankTag E.side e=k)

def bankOwed : Option Bool→Nat
  | some s => owed E s
  | none => transverse E

def bankFraction (k : Option Bool) := ratio (bankOwed E k) (bankEdges E k).length

def signedFraction (x : Fin (hostOrder b)) (s : Bool) :=
  bankFraction E (if s then some (E.side x) else none)

variable {d₀ k₀ : Nat} {Δ : Rat} (M : MenuPlan E.roster.templates d₀ k₀ Δ)

/-- Definitional alignment with the original uniform candidate menu;
no pointwise estimate is part of this identification. -/
structure OriginalMenu : Prop where
  table : M.T=E.roster.table (six_free E)
  weights : HEq M.w (E.roster.uniformWeight (six_free E))

theorem OriginalMenu.legal (Q : OriginalMenu E M) :
    ∀ a∈M.T,E.roster.positionLegal a := by
  rw [Q.table]
  exact E.roster.table_legal (six_free E)

theorem OriginalMenu.remain_eq (Q : OriginalMenu E M) (e : Edge (hostOrder b)) :
    remain M.T M.w (physicalToken t e)=1-realLoad E e := by
  have eq (S T : List (AtomChoice E.roster.templates)) (s : Fin S.length→Rat)
      (t' : Fin T.length→Rat) (h : S=T) (j : HEq s t') :
      remain S s (physicalToken t e)=1-baseLoad T t' (physicalToken t e) := by
    subst T
    rw [eq_of_heq j]
    rfl
  exact eq _ _ _ _ Q.table Q.weights

theorem bank_mem (e : Edge (hostOrder b)) (k : Option Bool) :
    e∈bankEdges E k ↔ e∈G.edges ∧ bankTag E.side e=k := by
  simp only [bankEdges,List.mem_filter,decide_eq_true_eq]

theorem bank_sum (ok : ∀ a∈M.T,E.roster.positionLegal a) (k : Option Bool) :
    ((bankEdges E k).map fun e => remain M.T M.w (physicalToken t e)).sum =
      (bankOwed E k:Rat) := by
  rw [bankEdges,sum_filter_as_ite]
  cases k with
  | none =>
    change _=(transverse E:Rat)
    rw [← MenuPlan.crossing_vacancy E M ok]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    by_cases he : E.side e.low=E.side e.high <;> simp [bankTag,he,Rat.mul_zero,Rat.mul_one]
  | some s =>
    change _=(owed E s:Rat)
    rw [← MenuPlan.diagonal_vacancy E M ok]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    unfold bankTag EBook.edgeDiagonal EFlip.diagonal
    cases E.side e.low <;> cases E.side e.high <;> cases s <;>
      simp [Rat.mul_zero,Rat.mul_one]

theorem bankFraction_range (ok : ∀ a∈M.T,E.roster.positionLegal a) (k : Option Bool) :
    0≤bankFraction E k ∧ bankFraction E k≤1 := by
  by_cases p : 0<(bankEdges E k).length
  · have hi (e : Edge (hostOrder b)) (_ : e∈bankEdges E k) :
        remain M.T M.w (physicalToken t e)≤1 := by
      have z : 0 ≤ baseLoad M.T M.w (physicalToken t e) := by
        rw [←mean_retained]
        exact sum_nonneg _ _ (fun i _ => M.R.nonnegative i)
      unfold remain
      grind only
    have cap := rat_sum_map_le (bankEdges E k) _ (fun _ => 1) hi
    rw [bank_sum E M ok,rat_sum_const,Rat.mul_one] at cap
    exact ratio_one p (Rat.natCast_le_natCast.mp cap)
  · have a : (bankEdges E k).length=0 := by omega
    rw [bankFraction,ratio,a,Rat.natCast_ofNat,Rat.div_def,Rat.inv_zero,Rat.mul_zero]
    exact ⟨Rat.le_refl,by decide⟩

theorem signedFraction_range (ok : ∀ a∈M.T,E.roster.positionLegal a) (x) (s) :
    0≤signedFraction E x s ∧ signedFraction E x s≤1 := bankFraction_range E M ok _

private theorem endpoint_mean {α : Type} (L : List α) (f : α → Rat)
    (e : α) (m : e∈L) (a b : Rat) (bill : Nat)
    (cost : (L.map f).sum=(bill:Rat))
    (band : ∀ x∈L,a≤1-f x ∧ 1-f x≤b) :
    Near (f e) (ratio bill L.length) (b-a) := by
  have p := List.length_pos_of_mem m
  have t := Rat.natCast_pos.mpr p
  have u := rat_sum_map_le L (fun _ => 1-b) f (by
    intro x hx
    have := (band x hx).2
    grind only)
  have v := rat_sum_map_le L f (fun _ => 1-a) (by
    intro x hx
    have := (band x hx).1
    grind only)
  rw [cost,rat_sum_const,←ratio_value (a:=bill) p,Rat.mul_comm (ratio _ _)] at u v
  have r := Rat.le_of_mul_le_mul_left u t
  have s := Rat.le_of_mul_le_mul_left v t
  obtain ⟨g,h⟩ := band _ m
  constructor <;> grind only

variable {w d l h : Rat} {q : Option Bool→CountWindow}

theorem pointwise_physical (Q : OriginalMenu E M) (H : PressureInput E w d l h q)
    (e : Edge (hostOrder b)) (he : e∈G.edges) :
    Near (remain M.T M.w (physicalToken t e)) (bankFraction E (bankTag E.side e))
      ((q (bankTag E.side e)).width w d l h) := by
  let k := bankTag E.side e
  apply endpoint_mean (bankEdges E k) (fun e => remain M.T M.w (physicalToken t e))
    e ((bank_mem E e k).mpr ⟨he,rfl⟩) _ _ _ (bank_sum E M (Q.legal E M) k)
  intro x m
  obtain ⟨hx,z⟩ := (bank_mem E x k).mp m
  have p := real_chamber E H x hx
  rw [z] at p
  rw [Q.remain_eq E M,show 1-(1-realLoad E x)=realLoad E x by grind only]
  exact p

theorem pair_tag {v : Nat} (s : Fin v→Bool) (x y : Fin v) (ne : x≠y)
    (k : Bool) (hh : sideGood s x k y=true) :
    bankTag s (Edge.ofDistinct x y ne) = if k then some (s x) else none := by
  unfold sideGood at hh
  have right := beq_iff_eq.mp hh
  subst k
  unfold bankTag Edge.ofDistinct
  split <;> simp only [Edge.low,Edge.high,beq_iff_eq]
  · rfl
  · by_cases a : s x=s y <;> simp [a,Ne.symm]

/-- The exact form consumed by EForecast.from_D_gates. The rate is not
a freely fitted parameter: it is the actual vacancy fraction of the
corresponding block, forced by the original signed charges. -/
theorem physical_fit_side (Q : OriginalMenu E M) (H : PressureInput E w d l h q)
    {ε : Rat} (size : ∀ k,(q k).width w d l h≤ε) :
    ∀ x k y,G.Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
      Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
        (signedFraction E x k) ε := by
  intro x k y adj side ne
  have p := (pointwise_physical E M Q H _ (G.mem_edge_of_adj ne (G.adj_symm adj))).grow (size _)
  rw [pair_tag E.side x y ne k side] at p
  exact p

end BHPT.PathCase.StageG
