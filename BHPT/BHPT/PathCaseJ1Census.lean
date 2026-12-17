module
public import BHPT.PathChestSignedCenter

@[expose] public section

/-! Double counting of the immutable eleven-edge request occurrences.
The side totals concern the same physical layout, with no randomness. -/

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.Nibble Engine

namespace J1Census

variable {b g n : Nat} {L : SideLayout b}
local notation "V" => Fin (hostOrder b)

private theorem named_inj (c : Bool) :
    Function.Injective (FStock.named L c) := by
  intro i j h
  exact (FStock.embed L c).injective h

theorem named_color (side : V → Bool)
    (sl : ∀ i, side (L.left.toFun i) = false)
    (sr : ∀ i, side (L.right.toFun i) = true) (c : Bool) (i : Fin b) :
    side (FStock.named L c i) = c := by
  cases c
  · exact sl i
  · exact sr i

theorem named_exists {x : V} (hx : x ≠ L.special) :
    ∃ c i, FStock.named L c i = x := by
  rcases L.exhaustive x with h | ⟨i,h⟩ | ⟨i,h⟩
  · contradiction
  · exact ⟨false,i,h⟩
  · exact ⟨true,i,h⟩

private theorem named_hit (side : V → Bool)
    (sl : ∀ i, side (L.left.toFun i) = false)
    (sr : ∀ i, side (L.right.toFun i) = true) (c : Bool) (x : V)
    (active : x ≠ L.special) :
    ((List.finRange b).map fun i => indicator (decide (FStock.named L c i = x))).sum =
      indicator (decide (side x = c)) := by
  obtain ⟨t,j,hj⟩ := named_exists (L:=L) active
  rw [←hj,named_color side sl sr]
  by_cases h : c=t
  · subst t
    rw [sum_events]
    have f : (fun i => decide (FStock.named L c i = FStock.named L c j)) =
        (fun i : Fin b => i == j) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq, beq_iff_eq] using
        (show FStock.named L c i = FStock.named L c j ↔ i=j from
          ⟨fun h => named_inj (L:=L) c h, congrArg _⟩)
    rw [f,←List.count_eq_countP,(List.nodup_finRange _).count_of_mem (List.mem_finRange _)]
    simp [indicator]
  · have no (i : Fin b) : FStock.named L c i ≠ FStock.named L t j := by
      intro e
      exact h ((named_color side sl sr c i).symm.trans
        ((congrArg side e).trans (named_color side sl sr t j)))
    simp only [no,decide_false,indicator,Bool.false_eq_true,ite_false]
    rw [rat_sum_const,Rat.mul_zero]
    simp [Ne.symm h]

private theorem one_pair (side : V → Bool)
    (sl : ∀ i, side (L.left.toFun i) = false)
    (sr : ∀ i, side (L.right.toFun i) = true) (c k : Bool) (a z : V)
    (ha : a ≠ L.special) (hz : z ≠ L.special) (ne : a ≠ z) :
    ((List.finRange b).map fun i => indicator
      (decide (FStock.named L c i=a ∨ FStock.named L c i=z) && ((side a==side z)==k))).sum =
      if k then (2:Rat)*(EFlip.diagonal c (side a) (side z):Rat)
      else indicator (decide (side a ≠ side z)) := by
  let e := indicator (((side a==side z)==k))
  have law (i : Fin b) : indicator
      (decide (FStock.named L c i=a ∨ FStock.named L c i=z) && ((side a==side z)==k)) =
      e*(indicator (decide (FStock.named L c i=a))+
        indicator (decide (FStock.named L c i=z))) := by
    by_cases r : FStock.named L c i=a <;> by_cases s : FStock.named L c i=z
    · exact False.elim (ne (r.symm.trans s))
    all_goals
      cases w : ((side a==side z)==k) <;> simp [e,r,s,w,indicator,ne,Ne.symm ne,Rat.add_zero,Rat.zero_add]
  rw [List.map_congr_left (fun i _ => law i),rat_sum_map_scale,rat_sum_map_add,
    named_hit side sl sr c a ha,named_hit side sl sr c z hz]
  cases k <;> cases c <;> cases h : side a <;> cases j : side z <;>
    simp [e,h,j,indicator,EFlip.diagonal,Rat.add_zero,Rat.zero_add] <;> grind only

private theorem int_sum_cast {α : Type} (A : List α) (f : α → Int) :
    (((A.map f).sum:Int):Rat) = (A.map fun x => (f x:Rat)).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp [List.sum_cons, Rat.intCast_add, ih]

def crossTotal (J : FProgram (hostOrder b) g n) (side : V → Bool) : Rat :=
  ((requestsOf J).map fun p => indicator (decide (side p.1 ≠ side p.2))).sum

def bankTotal (L : SideLayout b) (J : FProgram (hostOrder b) g n)
    (side : V → Bool) (c k : Bool) : Rat :=
  ((List.finRange b).map fun i => (requestsOn side (FStock.named L c i) k (requestsOf J):Rat)).sum

theorem bank_total (J : FProgram (hostOrder b) g n) (side : V → Bool)
    (sl : ∀ i, side (L.left.toFun i) = false)
    (sr : ∀ i, side (L.right.toFun i) = true)
    (active : ∀ a, (J.ends a).1 ≠ L.special ∧ (J.ends a).2 ≠ L.special) (c k : Bool) :
    bankTotal L J side c k = if k then (2:Rat)*(longDiag J side c:Rat) else crossTotal J side := by
  unfold bankTotal
  have h (p : V×V) (hp : p∈requestsOf J) :
      ((List.finRange b).map fun i => indicator
        (decide (FStock.named L c i=p.1 ∨ FStock.named L c i=p.2) && ((side p.1==side p.2)==k))).sum =
        if k then (2:Rat)*(EFlip.diagonal c (side p.1) (side p.2):Rat)
        else indicator (decide (side p.1 ≠ side p.2)) := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact one_pair side sl sr c k _ _ (active a).1 (active a).2 (J.apart a)
  simp only [requestsOn,←sum_events]
  rw [rat_sum_map_swap,List.map_congr_left h]
  cases k
  · rfl
  · simp only [ite_true,longDiag,int_sum_cast,rat_sum_map_scale]

theorem request_classes (J : FProgram (hostOrder b) g n) (side : V → Bool) :
    (longDiag J side false:Rat)+(longDiag J side true:Rat)+crossTotal J side=(n:Rat) := by
  unfold longDiag crossTotal
  simp only [int_sum_cast,←rat_sum_map_add]
  have h (p : V×V) : (EFlip.diagonal false (side p.1) (side p.2):Rat)+
      (EFlip.diagonal true (side p.1) (side p.2):Rat)+indicator (decide (side p.1≠side p.2))=1 := by
    cases r : side p.1 <;> cases t : side p.2 <;> simp [indicator,EFlip.diagonal,Rat.add_zero,Rat.zero_add]
  rw [List.map_congr_left (fun p _ => h p),rat_sum_const,Rat.mul_one]
  simp [requestsOf]

private theorem sum_le {α : Type} (A : List α) (f g : α→Rat)
    (h : ∀ x∈A,f x≤g x) : (A.map f).sum≤(A.map g).sum := by
  induction A with
  | nil => exact Rat.le_refl
  | cons a A ih =>
    have p := h a (by simp)
    have q := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    grind only

private theorem sum_near {α : Type} (A : List α) (f : α→Rat) (c e : Rat)
    (h : ∀ x∈A,Near (f x) c e) :
    Near (A.map f).sum ((A.length:Rat)*c) ((A.length:Rat)*e) := by
  have u := sum_le A f (fun _ => c+e) (fun x hx => (h x hx).up)
  have d := sum_le A (fun _ => c) (fun x => f x+e) (fun x hx => (h x hx).down)
  rw [rat_sum_const,Rat.mul_add] at u
  rw [rat_sum_const,rat_sum_map_add,rat_sum_const] at d
  exact ⟨u,d⟩

/-- Because the two banks have the same size, all four total incidence
classes are near the same number. Since their sum is exactly 2*n,
each diagonal's request count is near n/4, including the correction
for the fact that a diagonal request is counted at both ends. -/
theorem long_diag_of_star (J : FProgram (hostOrder b) g n) (side : V → Bool)
    (sl : ∀ i, side (L.left.toFun i) = false)
    (sr : ∀ i, side (L.right.toFun i) = true)
    (active : ∀ a, (J.ends a).1 ≠ L.special ∧ (J.ends a).2 ≠ L.special)
    {long jerr : Rat}
    (rows : ∀ c i k, Near (requestsOn side (FStock.named L c i) k (requestsOf J):Rat) long jerr)
    (c : Bool) :
    Near (longDiag J side c:Rat) ((n:Rat)/4) ((b:Rat)*jerr) := by
  have fit (s k : Bool) : Near (bankTotal L J side s k) ((b:Rat)*long) ((b:Rat)*jerr) := by
    simpa only [bankTotal,List.length_finRange] using
      sum_near (List.finRange b) _ long jerr (fun i _ => rows s i k)
  have a := fit false true
  have d := fit true true
  have x := fit false false
  rw [bank_total J side sl sr active false true] at a
  rw [bank_total J side sl sr active true true] at d
  rw [bank_total J side sl sr active false false] at x
  simp only [ite_true,Bool.false_eq_true,ite_false] at a d x
  have h := request_classes J side
  have cancel : ((n:Rat)/4)*4=(n:Rat) := Rat.div_mul_cancel (by decide)
  obtain ⟨au,ad⟩ := a
  obtain ⟨du,dd⟩ := d
  obtain ⟨xu,xd⟩ := x
  have e0 : 0≤(b:Rat)*jerr := by grind only
  cases c <;> constructor <;> grind only

end J1Census
end BHPT.PathCase.StageG
