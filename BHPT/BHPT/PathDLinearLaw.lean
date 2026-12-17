module
public import BHPT.PathDLinearWords

@[expose] public section

/-! A constant Bernoulli rate for eligible indices makes all D forecasts
linear combinations of ordinary preselection counts. The exact quota
is restored by the row and column trim, not by independent redraws. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

open DLaw

def both (i : Fin j) (x : Fin b) (c : Role) :=
  bit (D.before i (FStock.named L false x)) (D.before i (FStock.named L true x)) c

def cost (i : Fin j) (x : Fin b) (c : Role) := indicator (both D i x c)

theorem eligible_iff (i : Fin j) (x : Fin b) :
    x∈eligible D i ↔ both D i x .z=true := by
  change x∈L.eligible (D.before i) ↔
    (D.before i (L.left.toFun x) && D.before i (L.right.toFun x)) = true
  simp [SideLayout.eligible]

def Flat (R : Resources (eligible D) q) (p : Rat) : Prop :=
  ∀ a,rowLaw (eligible D) R.mass a=p

variable {D} {R : Resources (eligible D) q} {p : Rat} (flat : Flat D R p)

include flat in
theorem actual_rate (i : Fin j) (x : Fin b) :
    DPair.Probe.prob (eligible D) R.mass (i,x) =
      if both D i x .z then p else 0 := by
  simp only [DPair.Probe.prob,eligible_iff,flat (i,x)]

include flat in
theorem combine_gate (i : Fin j) (x : Fin b) (c : Role) :
    indicator (prior D i (c,x)) *
      prescribedWeight (DPair.Probe.prob (eligible D) R.mass (i,x)) (some (demand c)) =
      thin p (cost D i x) c := by
  rw [actual_rate flat]
  have h := thin_bit p (D.before i (FStock.named L false x))
    (D.before i (FStock.named L true x)) c
  cases c <;> exact h.symm

include flat in
theorem product_gate (i : Fin j) (W : List (Site b)) :
    (if W.all (prior D i) then
      (W.map fun a => prescribedWeight
        (DPair.Probe.prob (eligible D) R.mass (i,a.2)) (some (demand a.1))).prod else 0) =
      body (fun x => thin p (cost D i x)) W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨c,x⟩ := a
    have e := combine_gate flat i x c
    rw [List.all_cons,List.map_cons,List.prod_cons,body,List.map_cons,List.prod_cons,
      ←e,←show body (fun x => thin p (cost D i x)) W =
        (W.map fun a => thin p (cost D i a.2) a.1).prod from rfl,←ih]
    cases h : prior D i (c,x) <;> cases u : W.all (prior D i) <;> simp [indicator]

include flat in
theorem col_mean (W : List (Site b)) :
    columnMean D R (vertical D W) =
      ((List.finRange j).map fun i => body (fun x => thin p (cost D i x)) W).sum := by
  unfold columnMean DPair.Probe.mean
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simpa only [vertical,List.map_map,Function.comp_def,down] using product_gate flat i W

theorem indicator_count {α : Type} (X : List α) (f : α→Bool) :
    (X.map fun i => indicator (f i)).sum = (X.countP f:Rat) := by
  rw [List.countP_eq_length_filter]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]

theorem old_product (W : List (Site b)) :
    ((List.finRange j).map fun i => body (cost D i) W).sum =
      ((FStock.guestCount (fun i => W.all (fun x => both D i x.2 x.1))):Rat) := by
  unfold FStock.guestCount
  rw [←indicator_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  induction W with
  | nil => simp [body,indicator]
  | cons a W ih =>
    unfold body at ih ⊢
    rw [List.map_cons,List.prod_cons,List.all_cons,ih]
    cases h : both D i a.2 a.1 <;> simp [cost,h,indicator] <;> rfl

def tallyAt {n : Nat} (gate : Fin n→Bool) (f : Fin n→Role→Bool) (r : Role) :=
  ((List.finRange n).countP (fun i => gate i && f i r):Rat)

theorem transformed {n : Nat} (gate : Fin n→Bool) (f : Fin n→Role→Bool)
    (p : Rat) (c : Role) :
    ((List.finRange n).map fun i =>
      if gate i then thin p (fun r => indicator (f i r)) c else 0).sum =
      thin p (tallyAt gate f) c := by
  have eq : tallyAt gate f = fun r =>
      ((List.finRange n).map fun i => indicator (gate i && f i r)).sum := by
    funext r
    rw [indicator_count];rfl
  rw [eq,←thin_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases h : gate i <;> cases c <;> simp [thin,indicator] <;> grind only

end BHPT.PathCase.StageG.Arm
