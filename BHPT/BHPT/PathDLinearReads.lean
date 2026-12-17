module
public import BHPT.PathDLinearLaw

@[expose] public section

/-! Reprice each real pre-D line without replacing any conditional
intersection by a product of independent marginals. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

open DLaw

def rowHits (i : Fin j) (gate : Fin b→Bool) :=
  tallyAt gate (both D i)

def crossHits (x : V) (y : Fin b) :=
  tallyAt (fun i => decide (D.oldMask i x)) (fun i => both D i y)

def bank (s : Bool) : Role := if s then .y else .x

noncomputable def lane (L : SideLayout b) (G : Graph (hostOrder b)) (c : Role)
    (A : List (Site b)) := condition (A.map (aimBit L G c))

noncomputable def sites (L : SideLayout b) (G : Graph (hostOrder b)) (s : Bool)
    (A : List V) (x : Fin b) := A.all fun y => AdjBit G (FStock.named L s x) y

noncomputable def nearSite (L : SideLayout b) (G : Graph (hostOrder b)) (s : Bool)
    (x : V) (y : Fin b) := AdjBit G x (FStock.named L s y)

variable {D} {R : Resources (eligible D) q} {p : Rat} (flat : Flat D R p)

include flat in
theorem fixed_line (i : Fin j) (c : Role) (g : Fin b→Bool) :
    horizontal D R ⟨fun x => prior D i (c,x) && g x,[(i,demand c)]⟩ =
      thin p (rowHits D i g) c := by
  rw [rowHits,←transformed]
  unfold horizontal DPair.Probe.mean
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (if prior D i (c,x) && g x then
    ([prescribedWeight (DPair.Probe.prob (eligible D) R.mass (i,x)) (some (demand c))]).prod
      else 0) = if g x then thin p (cost D i x) c else 0
  rw [←combine_gate flat]
  cases a : g x <;> cases h : prior D i (c,x) <;> simp [indicator]

include flat in
theorem line_mean (i : Fin j) (c : Role) (A : List (Site b)) :
    horizontal D R (line D i c A) =
      thin p (rowHits D i (lane L G c A)) c :=
  fixed_line flat i c _

include flat in
theorem pool_mean (i : Fin j) (s : Bool) (A : List V) :
    horizontal D R (poolLine D i s A) =
      thin p (rowHits D i (sites L G s A)) (bank s) := by
  have h := fixed_line flat i (bank s) (sites L G s A)
  cases s <;> simpa only [bank,prior,sites,↓reduceIte,demand,poolLine,
    Bool.false_eq_true,Bool.and_comm] using h

include flat in
theorem picked_mean (i : Fin j) (s : Bool) (x : V) :
    horizontal D R (pickedLine L G i s x) =
      thin p (rowHits D i (nearSite L G s x)) .z := by
  simpa only [prior,demand,nearSite,pickedLine,Bool.true_and] using
    fixed_line flat i .z (nearSite L G s x)

include flat in
theorem old_mean (x : V) (s : Bool) (y : Fin b) :
    columnMean D R (oldCross D x s y) =
      thin p (crossHits D x y) (bank s) := by
  rw [crossHits,←transformed]
  unfold columnMean DPair.Probe.mean
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have a : prior D i (bank s,y) = D.before i (FStock.named L s y) := by cases s <;> rfl
  have g : demand (bank s)=false := by cases s <;> rfl
  change (if D.before i (FStock.named L s y) && decide (D.oldMask i x) then
    ([prescribedWeight (DPair.Probe.prob (eligible D) R.mass (i,y)) (some false)]).prod
      else 0) = if decide (D.oldMask i x) then thin p (cost D i y) (bank s) else 0
  rw [←combine_gate flat,a,g]
  cases b : decide (D.oldMask i x) <;> cases e : D.before i (FStock.named L s y) <;>
    simp [indicator]

end BHPT.PathCase.StageG.Arm
