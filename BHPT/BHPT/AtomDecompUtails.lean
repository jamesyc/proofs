module
public import BHPT.AtomDecompUjoint
public import BHPT.NibbleSignedStock

@[expose] public section

/-! The tail is charged to the unsorted, genuine per-position
squared coefficients; sorting is only in the proof. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Nibble Coins
variable {α : Type}

def power (W : List (Card α)) := (W.map (fun w => w.height*w.height)).sum

theorem power_burn (l : Rat) (W : List (Card α)) :
    total l ((Card.sorted W).map Card.width)=32*l*l*power W := by
  rw [total,List.map_map,rat_sum_perm (Card.perm W),power,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_def,Card.width,burn]
  grind

namespace Card

def minus (a : Card α) : Card α where
  height := a.height
  nonneg := a.nonneg
  test x := -(a.test x)
  unit x := (a.unit x).neg

theorem flip_eval (W : List (Card α)) (L : List α) :
    eval (W.map minus) L=(-1)*eval W L := by
  induction W generalizing L with
  | nil => change 0=(-1:Rat)*0; grind
  | cons t T ih =>
    cases L with
    | nil =>
      change 0=(-1:Rat)*0
      grind
    | cons x L =>
      rw [List.map_cons,eval_head,eval_head,ih]
      simp only [value,minus]
      grind

end Card

namespace Block

def reserve (S : List (Block α)) := (S.map fun b => power b.entries).sum

theorem reserve_eq (l : Rat) (S : List (Block α)) :
    total l (debts S)=32*l*l*reserve S := by
  unfold total debts reserve
  rw [Tariff.signed_flat,←rat_sum_map_scale]
  exact congrArg List.sum (List.map_congr_left (fun b _ => power_burn l b.entries))

def minus (b : Block α) : Block α where
  row := b.row
  entries := b.entries.map Card.minus
  exact_size := by rw [List.length_map,b.exact_size]

theorem reserve_minus (S : List (Block α)) : reserve (S.map minus)=reserve S := by
  simp only [reserve,List.map_map,Function.comp_def,minus,power,Card.minus]

theorem same_source (S : List (Block α)) : source (S.map minus)=source S := by
  rw [source,List.map_map]
  rfl

theorem small_minus {S : List (Block α)} {l} (h : Small S l) : Small (S.map minus) l := by
  intro b m w n
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,o,rfl⟩ := List.mem_map.mp n
  exact h a j c o

theorem sample_minus (S : List (Block α)) (L : List (List α)) :
    sample (S.map minus) L=(-1)*sample S L := by
  induction S generalizing L with
  | nil => simp [sample]
  | cons h S ih =>
    cases L with
    | nil => simp [sample]
    | cons q L =>
      simp only [List.map_cons,sample,minus,Card.flip_eval,ih]
      grind

variable [DecidableEq α]

theorem predicted_minus (S : List (Block α)) :
    predicted (S.map minus)=(-1)*predicted S := by
  rw [←center_exact,same_source,←center_exact,←joint_scale]
  exact congrArg (jointMean _) (funext (sample_minus S))

theorem high (S : List (Block α)) (q : TailScale) (small : Small S q.scale)
    (budget : 32*q.scale*q.scale*reserve S≤1/2) :
    jointMean (source S)
      (fun L => indicator (decide (q.error≤sample S L-predicted S)))≤q.loss :=
  q.resolve_bound _ (upper S q small (by rw [reserve_eq]; exact budget))

theorem low (S : List (Block α)) (q : TailScale) (small : Small S q.scale)
    (budget : 32*q.scale*q.scale*reserve S≤1/2) :
    jointMean (source S)
      (fun L => indicator (decide (q.error≤predicted S-sample S L)))≤q.loss := by
  have p := high (S.map minus) q (small_minus small) (by rw [reserve_minus]; exact budget)
  have z (x y : Rat) : (-1)*x-(-1)*y=y-x := by grind
  simpa only [same_source,sample_minus,predicted_minus,z] using p

theorem two_sided (S : List (Block α)) (q : TailScale) (small : Small S q.scale)
    (budget : 32*q.scale*q.scale*reserve S≤1/2) :
    jointMean (source S)
      (fun L => indicator (decide (q.error≤sample S L-predicted S ∨
        q.error≤predicted S-sample S L)))≤q.loss+q.loss := by
  have m (p u : Prop) [Decidable p] [Decidable u] :
      indicator (decide (p ∨ u))≤indicator (decide p)+indicator (decide u) := by
    by_cases h : p <;> by_cases k : u <;> simp [indicator,h,k] <;> grind
  have t := rat_add_le (high S q small budget) (low S q small budget)
  rw [←joint_add] at t
  exact Rat.le_trans (joint_mono (fun _ _ => m _ _)) t

end Block
end BHPT.AtomPrep.PinSample.Meter
