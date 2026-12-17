module
public import BHPT.AtomDecompUswing

@[expose] public section

/-! Independent hub rows, but a single ordered injection within
each row. The same draw can be tested against any finite list
of signed arrays, each with its own ordering of the coefficients. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Nibble Coins
variable {α : Type}

structure Block (α : Type) where
  row : Fibre α
  entries : List (Card α)
  exact_size : entries.length=row.need

namespace Block

def source (S : List (Block α)) := S.map row
def widths (B : Block α) := (Card.sorted B.entries).map Card.width
def debts (S : List (Block α)) := S.flatMap widths

def sample : List (Block α)→List (List α)→Rat
  | B::S,q::L => Card.eval B.entries q+sample S L
  | _,_ => 0

def Small (S : List (Block α)) (rate : Rat) :=
  ∀ b∈S,∀ w∈b.entries,rate*w.width≤1/2

variable [DecidableEq α]

def windows (S : List (Block α)) :=
  S.flatMap (fun b => Card.charges b.row.bank (Card.sorted b.entries))

def predicted (S : List (Block α)) :=
  (S.map fun b => Card.center b.row.bank b.entries).sum

theorem center_exact (S : List (Block α)) :
    jointMean (source S) (sample S)=predicted S := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    change takeMean b.row.bank b.row.need (fun q =>
      jointMean (source S) (fun L => Card.eval b.entries q+sample S L))=
      Card.center b.row.bank b.entries + predicted S
    simp only [joint_add,joint_const,uniform_add,uniform_const,ih]
    rw [Card.center,b.exact_size]

theorem moment (G : Grid) (S : List (Block α)) (t : Rat) (small : Small S G.l)
    (clear : Cleared (windows S) G.k) :
    jointMean (source S) (fun L => G.rise (t+(sample S L-predicted S))) ≤
      G.rise t*price G.l (debts S) := by
  induction S generalizing t with
  | nil =>
    change G.rise (t+(0-0))≤G.rise t*1
    rw [Rat.sub_self,Rat.add_zero,Rat.mul_one]
    exact Rat.le_refl
  | cons b S ih =>
    have left : Cleared (Card.charges b.row.bank (Card.sorted b.entries)) G.k :=
      fun x m => by apply clear; rw [windows,List.flatMap_cons]; exact List.mem_append_left _ m
    have right : Cleared (windows S) G.k :=
      fun x m => by apply clear; rw [windows,List.flatMap_cons]; exact List.mem_append_right _ m
    have sh : Small S G.l := fun a h => small a (List.mem_cons_of_mem _ h)
    let y := fun q => t+Card.delta b.row.bank b.entries q
    let opt := price G.l (debts S)
    let Z := fun q => jointMean (source S) (fun L =>
      G.rise (t+(sample (b::S) (q::L)-predicted (b::S))))
    have point (q : List α) : Z q≤opt*G.rise (y q) := by
      have e (L : List (List α)) :
          t+(sample (b::S) (q::L)-predicted (b::S))=
            y q+(sample S L-predicted S) := by
        simp only [sample,predicted,List.map_cons,List.sum_cons,y,Card.delta]
        grind
      unfold Z
      simp only [e]
      rw [Rat.mul_comm]
      exact ih (y q) sh right
    have k := uniform_mono b.row.distinct b.row.enough (f:=Z) (g:=fun q => opt*G.rise (y q))
      (fun q _ _ _ => point q)
    rw [uniform_scale,←b.exact_size] at k
    have bound := Card.bound G b.row.distinct b.entries (b.exact_size.symm ▸ b.row.enough)
      (small b List.mem_cons_self) left t
    have z := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt (price_pos G.l (debts S)))
    change takeMean b.row.bank b.row.need Z ≤ _
    rw [←b.exact_size]
    apply Rat.le_trans k
    apply Rat.le_trans z
    have e : price G.l (debts (b::S))=price G.l b.widths*price G.l (debts S) := by
      rw [debts,List.flatMap_cons,join_price]
      rfl
    rw [e]
    change _*(G.rise t*price G.l b.widths)≤_
    grind

theorem upper (S : List (Block α)) (q : TailScale) (small : Small S q.scale)
    (budget : total q.scale (debts S)≤1/2) :
    q.cost*jointMean (source S)
      (fun L => indicator (decide (q.error≤sample S L-predicted S)))≤2 := by
  obtain ⟨k,k0,clear⟩ := finite_clear ((q.error/(q.order:Rat))::windows S)
  let G : Grid := ⟨k,k0,q.scale,q.scale0⟩
  have exactUnit : G.accurate (q.error/(q.order:Rat)) := clear _ List.mem_cons_self
  have mi := moment G S 0 small (fun x m => clear x (List.mem_cons_of_mem _ m))
  simp only [G.zero,Rat.zero_add,Rat.one_mul] at mi
  rw [←joint_scale]
  exact Rat.le_trans (joint_mono (fun L _ => G.indicator_bound q rfl exactUnit _))
    (Rat.le_trans mi (price_two _ _ budget))

end Block
end BHPT.AtomPrep.PinSample.Meter
