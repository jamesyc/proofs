module
public import BHPT.PathChestOuterRows
public import BHPT.PathOrderDAnchorCensus

@[expose] public section

/-! Only three kinds of raw, unweighted counts remain: an anchor
incidence behind an opposite free mask, two simultaneous free masks,
and a free site's neighbors in its own anchor list. No arm pairing
is visible in these counts. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)


noncomputable def pinRows (x y : V) :=
  ((List.finRange j).map fun i => if D.free i y then
    D.anchorSum i (fun a => tally (x=a)) else 0).sum

noncomputable def neighbors (i : Fin j) (x : V) :=
  D.anchorSum i (fun a => tally (G.Adj x a))

noncomputable def bothRows (x y z : V) :=
  ((group D x y).map fun i => neighbors D i z).sum

private theorem linear (i : Fin j) (p q' : Rat) (f g : V→Rat) :
    D.anchorSum i (fun x => p*f x + q'*g x) =
      p*D.anchorSum i f + q'*D.anchorSum i g := by
  unfold DBook.anchorSum
  rw [←rat_sum_map_scale,←rat_sum_map_scale,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  grind only

private theorem sides (i : Fin j) (f g : V→Rat) :
    D.anchorSum i (fun x => f x + g x) = D.anchorSum i f + D.anchorSum i g := by
  simpa only [Rat.one_mul] using linear D i 1 1 f g

private theorem row_pin (i : Fin j) (x y : V) :
    D.anchorSum i (pin (D.free i) x y) =
      if D.free i y then D.anchorSum i (fun a => tally (x=a)) else 0 := by
  cases h : D.free i y <;> simp [pin,h,tally,DBook.anchorSum,rat_sum_const] <;> first | rfl | grind only

private theorem row_pair (i : Fin j) (x y : V) :
    D.anchorSum i (gate G (D.free i) x y) =
      if D.free i x && D.free i y then neighbors D i x else 0 := by
  cases u : D.free i x <;> cases v : D.free i y <;>
    simp [neighbors,gate,u,v,tally,DBook.anchorSum,rat_sum_const] <;> first | rfl | grind only

theorem physical_invoice (w d l h : Rat) (e : Edge (hostOrder b)) :
    let x := e.low
    let y := e.high
    Chain.roleBill (jobs D) w d l h e =
      one w d l h*(pinRows D x y + pinRows D y x) +
      two w d l h*(bothRows D x y x + bothRows D x y y) := by
  let f := fun i => armCost G (D.free i) w d l h e.low e.high
  rw [real_bill,D.arms_each_anchor f]
  change ((List.finRange j).map fun i => D.anchorSum i (f i)).sum = _
  dsimp only [f,pinRows,bothRows,group]
  rw [sum_filter_as_ite,sum_filter_as_ite,←rat_sum_map_add,←rat_sum_map_add,
    ←rat_sum_map_scale,←rat_sum_map_scale,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have eq := linear D i (one w d l h) (two w d l h)
    (fun z => pin (D.free i) e.low e.high z+pin (D.free i) e.high e.low z)
    (fun z => gate G (D.free i) e.low e.high z+gate G (D.free i) e.high e.low z)
  refine eq.trans ?_
  rw [sides,sides,row_pin,row_pin,row_pair,row_pair,Bool.and_comm (D.free i e.high)]

theorem slot_invoice (w d l h : Rat) (p : Fin j) (x : V) (paid : D.free p x=true) :
    Chain.slotBill (jobs D) w d l h (D.guest p) x =
      ((2*q:Nat):Rat)*bare w d l h + one w d l h*neighbors D p x := by
  let f (i : Fin j) (a b : V) :=
    if D.guest i=D.guest p ∧ D.free i x=true then
      bare w d l h + one w d l h*(tally (G.Adj x a)+tally (G.Adj x b)) else 0
  let cost := ((2*q:Nat):Rat)*bare w d l h + one w d l h*neighbors D p x
  have line (i : Fin j) :
      ((List.finRange q).map fun a => f i (D.old i a false) (D.new i a false) +
        f i (D.new i a true) (D.old i a true)).sum = if i == p then cost else 0 := by
    by_cases hit : i=p
    · subst i
      simp only [f,paid,and_self,ite_true,beq_self_eq_true,cost,neighbors,DBook.anchorSum]
      rw [←rat_sum_map_scale]
      have num : ((2*q:Nat):Rat)*bare w d l h =
          ((List.finRange q).map fun _ => 2*bare w d l h).sum := by
        rw [rat_sum_const,List.length_finRange,Rat.natCast_mul,Rat.natCast_ofNat]
        grind only
      rw [num,←rat_sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      grind only
    · have no : D.guest i ≠ D.guest p := fun m => hit (D.guestInj m)
      simp [f,no,beq_eq_false_iff_ne.mpr hit,Rat.zero_add,rat_sum_const,Rat.mul_zero]
  rw [slot_bill_roster,D.arm_rows f,List.map_congr_left (fun i _ => line i),
    ←sum_filter_as_ite,List.filter_beq,(List.nodup_finRange _).count_of_mem (List.mem_finRange p)]
  simp [cost,Rat.add_zero]

end BHPT.PathCase.StageG.Arm
