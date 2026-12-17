module
public import BHPT.AtomDecompUscale

@[expose] public section

/-! A row of true source columns and its conditional means. The
height of each card is fixed separately, so the largest row weight
is not charged to every pin. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Nibble Coins
variable {α : Type}

structure Card (α : Type) where
  height : Rat
  nonneg : 0≤height
  test : α→Rat
  unit : ∀ x,Box (test x) 1

namespace Card

def read (W : List (Card α)) (j : Nat) (x : α) :=
  (W[j]?).elim 0 fun r => r.test x

theorem read_unit (W : List (Card α)) (j : Nat) (x : α) :
    -1≤read W j x ∧ read W j x≤1 := by
  unfold read
  cases t : W[j]? with
  | none => change -(1:Rat)≤0 ∧ (0:Rat)≤1; decide
  | some r => exact r.unit x

theorem read_shift (w : Card α) (W : List (Card α)) :
    (fun j => read (w::W) (j+1))=read W := by
  funext j x
  simp only [read,List.getElem?_cons_succ]

def value (w : Card α) (x : α) := w.height*w.test x
def width (w : Card α) := 4*w.height

theorem width_nonneg (w : Card α) : 0≤w.width := Rat.mul_nonneg (by decide) w.nonneg

def eval (W : List (Card α)) := score (W.map height) (read W)

theorem eval_head (w : Card α) (W : List (Card α)) (u : α) (R : List α) :
    eval (w::W) (u::R)=w.value u+eval W R := by
  rw [eval,List.map_cons,score,read_shift]
  rfl

def desc (w t : Card α) := decide (t.height≤w.height)
def sorted (W : List (Card α)) := W.mergeSort desc

theorem perm (W : List (Card α)) : (sorted W).Perm W := List.mergeSort_perm ..

theorem order (W : List (Card α)) : (sorted W).Pairwise (fun w t => t.height≤w.height) := by
  have pw : (sorted W).Pairwise (fun a b => desc a b=true) :=
    List.pairwise_mergeSort (le:=desc)
      (fun _ _ _ s t => decide_eq_true (Rat.le_trans (of_decide_eq_true t) (of_decide_eq_true s)))
      (fun x y => by
        rw [Bool.or_eq_true]
        rcases (Rat.le_total (a:=y.height) (b:=x.height)) with h|h
        · exact .inl (decide_eq_true h)
        · exact .inr (decide_eq_true h)) W
  exact pw.imp (fun h => of_decide_eq_true h)

variable [DecidableEq α]
def center (A : List α) (W : List (Card α)) := takeMean A W.length (eval W)

def ahead (A : List α) (w : Card α) (W : List (Card α)) (u : α) :=
  w.value u+center (A.erase u) W

theorem next_mean (A : List α) (w : Card α) (W : List (Card α)) (u : α) :
    ahead A w W u=takeMean (A.erase u) W.length (fun R => eval (w::W) (u::R)) := by
  simp only [eval_head,uniform_add,uniform_const,ahead,center]

theorem center_step {A : List α} (live : A≠[]) (w : Card α) (W : List (Card α)) :
    center A (w::W)=avg A (ahead A w W) := by
  rw [center,List.length_cons,prefix_round _ _ _ live]
  unfold avg
  rw [List.map_congr_left (f:=ahead A w W) (fun u _ => next_mean A w W u)]

theorem step_close {A : List α} {w : Card α} {W : List (Card α)}
    (nd : A.Nodup) (fit : (w::W).length≤A.length)
    (low : ∀ t∈W,t.height≤w.height) {u v : α} (a : u∈A) (b : v∈A) :
    Close (ahead A w W u) (ahead A w W v) w.width := by
  have sm : ∀ t∈W.map height,0≤t ∧ t≤w.height := by
    intro t m
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
    exact ⟨z.nonneg,low z n⟩
  have t := next_score_coupled nd a b (W.map height) (read (w::W)) w.height
    w.nonneg (by rw [List.length_map]; exact fit) sm (read_unit _)
  rw [next_mean,next_mean]
  unfold nextScore at t
  rw [List.length_map] at t
  exact t

def increment (A : List α) (w : Card α) (W : List (Card α)) (u : α) :=
  ahead A w W u - center A (w::W)

theorem step_pay {A : List α} {w : Card α} {W : List (Card α)}
    (nd : A.Nodup) (fit : (w::W).length≤A.length)
    (low : ∀ t∈W,t.height≤w.height) {u : α} (a : u∈A) :
    Box (increment A w W u) w.width := by
  rw [increment,center_step (List.ne_nil_of_mem a)]
  exact avg_close (fun _ m _ n => step_close nd fit low m n) a

theorem step_zero {A : List α} (live : A≠[]) (w : Card α) (W : List (Card α)) :
    avg A (increment A w W)=0 := by
  unfold increment
  rw [avg_sub,avg_const _ live,center_step live,Rat.sub_self]

end Card
end BHPT.AtomPrep.PinSample.Meter
