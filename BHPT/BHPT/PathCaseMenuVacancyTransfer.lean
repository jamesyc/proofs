module
public import BHPT.PathCaseMenuFreeze
public import BHPT.PathCaseNativeScale
public import BHPT.AtomColorJointLaw
public import BHPT.PathCaseSignedVacancy

@[expose] public section

/-! Move the repaired native vacancy prediction to its uncolored
path-table product law. A reserve-coordinate hit is billed once per
affected word; distinct coordinates are not assumed independent
after ordinary jobs are paid. -/
namespace BHPT.PathCase
open BHPT.Coins BHPT.AtomPrep BHPT.Nibble BHPT.Binary BHPT.AtomPrep.PinMerge

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem signed_vacancy_error
    (L : List (List (BulkSite v g j)×List (BulkSite v g j))) (H : List (BulkStar v g))
    (A B : BulkSite v g j→Rat) (e : Rat)
    (good : Box ((signedWatch (S:=S) L H true).score A-(signedWatch (S:=S) L H true).score B) e)
    (bad : Box ((signedWatch (S:=S) L H false).score A-(signedWatch (S:=S) L H false).score B) e) :
    Box (signedIdeal L A-signedIdeal L B) (e+e) := by
  have b := good.sub bad
  have H1 := signed_stream L A
  have H2 := signed_stream L B
  change (signedWatch (S:=S) L H true).score A-(signedWatch (S:=S) L H false).score A =
    signedIdeal L A at H1
  change (signedWatch (S:=S) L H true).score B-(signedWatch (S:=S) L H false).score B =
    signedIdeal L B at H2
  rw [←H1,←H2]
  exact ⟨by have n := b.1; grind,by have n := b.2; grind⟩

private theorem unit_prod_bounds {α : Type} (L : List α) (u : α→Rat)
    (unit : ∀ a∈L,0≤u a ∧ u a≤1) : 0≤(L.map u).prod ∧ (L.map u).prod≤1 := by
  induction L with
  | nil =>
    change (0:Rat)≤1 ∧ 1≤1
    exact ⟨by decide,Rat.le_refl⟩
  | cons a L ih =>
    have u1 := unit a (by simp)
    have w := ih (fun x hx => unit x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.prod_cons]
    exact ⟨Rat.mul_nonneg u1.1 w.1,Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right u1.2 w.1) (by simpa only [Rat.one_mul] using w.2)⟩

theorem vacancy_menu_transfer (W : BulkVacancy S) (A B : BulkSite v g j→Rat)
    (on : BulkSite v g j→Bool) (d : Nat) (ε : Rat) (ε0 : 0≤ε)
    (units : ∀ x, (0≤A x ∧ A x≤1) ∧ (0≤B x ∧ B x≤1))
    (e : ∀ x,on x=true → Box (A x-B x) ε)
    (size : ∀ w∈W.terms,w.length≤d) :
    Box (W.score A-W.score B)
      ((W.terms.length:Rat)*(d:Rat)*ε+(W.terms.countP (fun a => a.any fun x => !on x):Rat)) := by
  let bad (a : List (BulkSite v g j)) := a.any fun x => !on x
  let F (a : List (BulkSite v g j)) := (a.map A).prod-(a.map B).prod
  let cap (a : List (BulkSite v g j)) := (d:Rat)*ε+indicator (bad a)
  have εd : 0≤(d:Rat)*ε := Rat.mul_nonneg Rat.natCast_nonneg ε0
  have w (a : List (BulkSite v g j)) (ha : a∈W.terms) : Box (F a) (cap a) := by
    cases b : bad a
    · have all (x : BulkSite v g j) (r : x∈a) : on x=true := by
        have p := List.any_eq_false.mp b x r
        cases c : on x
        · simp [c] at p
        · rfl
      have h := unit_products_error a A B ε (fun x _ => (units x).1) (fun x _ => (units x).2)
        (fun x m => e x (all x m))
      have y := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (size a ha)) ε0
      exact h.weaken (by simpa [cap,b,indicator,Rat.add_zero] using y)
    · have x := unit_prod_bounds a A (fun x _ => (units x).1)
      have y := unit_prod_bounds a B (fun x _ => (units x).2)
      simp only [F,cap,b,indicator,ite_true]
      -- The bad word is not charged a small error.
      exact ⟨by grind,by grind⟩
  have agg (L : List (List (BulkSite v g j))) (sub : L⊆W.terms) :
      Box (L.map F).sum (L.map cap).sum := by
    induction L with
    | nil => change Box 0 0; exact ⟨by decide,Rat.le_refl⟩
    | cons x R ih =>
      exact (w x (sub (List.mem_cons_self ..))).add (ih (fun z h => sub (List.mem_cons_of_mem _ h)))
  have a := agg W.terms (List.Subset.refl _)
  have b : (W.terms.map F).sum=W.score A-W.score B := by
    simp only [F,BulkVacancy.score,Rat.sub_eq_add_neg,rat_sum_map_add]
    have h := rat_sum_map_scale W.terms (fun a => (a.map B).prod) (-1)
    simp only [Rat.neg_mul,Rat.one_mul] at h
    rw [h]
  have c : (W.terms.map cap).sum=
      ((W.terms.length:Rat)*(d:Rat)*ε+(W.terms.countP bad:Rat)) := by
    unfold cap
    rw [rat_sum_map_add,rat_sum_const,Rat.mul_assoc]
    unfold indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,List.countP_eq_length_filter]
  simpa only [b,c] using a

end BHPT.PathCase
