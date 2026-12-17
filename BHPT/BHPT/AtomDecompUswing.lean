module
public import BHPT.AtomDecompUswap

@[expose] public section

/-! Exact finite moment estimate, conditional on the true bank.
The shift argument permits arbitrary additional independent hubs
while clearing only the list of one-step martingale differences. -/
namespace BHPT.AtomPrep.PinSample.Meter.Card
open Nibble Coins
variable {α : Type} [DecidableEq α]

def charges (A : List α) : List (Card α)→List Rat
  | [] => []
  | w::W => w.width :: (A.flatMap fun u =>
      increment A w W u :: charges (A.erase u) W)

def delta (A : List α) (W : List (Card α)) (L : List α) :=
  eval W L - center A W

theorem delta_head (A : List α) (w : Card α) (W : List (Card α)) (u : α) (L : List α) :
    delta A (w::W) (u::L) = increment A w W u + delta (A.erase u) W L := by
  simp only [delta,increment,ahead,eval_head]
  grind

def moment (G : Grid) (A : List α) (W : List (Card α)) (t : Rat) :=
  takeMean A W.length (fun L => G.rise (t+delta A W L))

theorem moment_step (G : Grid) {A : List α} (live : A≠[])
    (w : Card α) (W : List (Card α)) (t : Rat) :
    moment G A (w::W) t=avg A (fun u => moment G (A.erase u) W (t+increment A w W u)) := by
  rw [moment,List.length_cons,prefix_round _ _ _ live]
  simp only [delta_head,←Rat.add_assoc]
  rfl

theorem next_price (G : Grid) {A : List α} {w : Card α} {W : List (Card α)}
    (nd : A.Nodup) (fit : (w::W).length≤A.length)
    (low : ∀ b∈W,b.height≤w.height) (pay : G.accurate w.width)
    (tiny : G.l*w.width≤1/2)
    (steps : ∀ u∈A,G.accurate (increment A w W u)) (t : Rat) :
    avg A (fun u => G.rise (t+increment A w W u)) ≤
      G.rise t*(1+burn G.l w.width) := by
  have live : A≠[] := fun h => by simp [h] at fit
  let f := fun u => (1+burn G.l w.width)+G.l*increment A w W u
  have a := avg_order A (fun u => G.rise (t+increment A w W u)) (fun u => G.rise t*f u)
    (fun u m => G.priced _ (steps u m) pay w.width_nonneg tiny (step_pay nd fit low m))
  unfold f at a
  rw [avg_factor,avg_add,avg_const _ live,avg_factor,step_zero live,Rat.mul_zero,Rat.add_zero] at a
  exact a

theorem ordered_bound (G : Grid) {A : List α} (nd : A.Nodup) (W : List (Card α))
    (fit : W.length≤A.length) (ord : W.Pairwise (fun w t => t.height≤w.height))
    (tiny : ∀ w∈W,G.l*w.width≤1/2) (clear : Cleared (charges A W) G.k) (t : Rat) :
    moment G A W t ≤ G.rise t * price G.l (W.map width) := by
  induction W generalizing A t with
  | nil =>
    change G.rise (t+(0-0))≤G.rise t*1
    rw [Rat.sub_self,Rat.add_zero,Rat.mul_one]
    exact Rat.le_refl
  | cons w W ih =>
    have live : A≠[] := fun h => by simp [h] at fit
    have bill : G.accurate w.width := clear _ (by simp [charges])
    have split (u) (m : u∈A) :
        G.accurate (increment A w W u) ∧ Cleared (charges (A.erase u) W) G.k := by
      have left : ∀ x∈increment A w W u::charges (A.erase u) W, x∈charges A (w::W) := by
        intro x a
        rw [charges]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,m,a⟩)
      exact ⟨clear _ (left _ List.mem_cons_self),fun _ a => clear _ (left _ (List.mem_cons_of_mem _ a))⟩
    have z := List.pairwise_cons.mp ord
    let q := price G.l (W.map width)
    have rem (u : α) (m : u∈A) :
        moment G (A.erase u) W (t+increment A w W u) ≤
        q*G.rise (t+increment A w W u) := by
      rw [Rat.mul_comm]
      apply ih (nd.erase u) _ z.2 (fun a b => tiny a (List.mem_cons_of_mem _ b)) (split u m).2
      rw [List.length_erase_of_mem m]
      simp only [List.length_cons] at fit
      omega
    rw [moment_step G live]
    refine Rat.le_trans (avg_order _ _ _ rem) ?_
    rw [avg_factor]
    have r := Rat.mul_le_mul_of_nonneg_left
      (next_price G nd fit z.1 bill (tiny w List.mem_cons_self) (fun u m => (split u m).1) t)
      (Rat.le_of_lt (price_pos G.l (W.map width)))
    change q*_≤ G.rise t*((1+burn G.l w.width)*q)
    apply Rat.le_trans r
    change q*(G.rise t*(1+burn G.l w.width))≤_
    grind

theorem bound (G : Grid) {A : List α} (nd : A.Nodup) (W : List (Card α))
    (fit : W.length≤A.length) (tiny : ∀ w∈W,G.l*w.width≤1/2)
    (clear : Cleared (charges A (sorted W)) G.k) (t : Rat) :
    moment G A W t ≤ G.rise t * price G.l ((sorted W).map width) := by
  have s := perm W
  have pf := ordered_bound G nd (sorted W) (by rw [s.length_eq]; exact fit)
    (order W) (fun a m => tiny _ (s.mem_iff.mp m)) clear t
  unfold moment delta at *
  rw [sort_center nd W fit,uniform_cards nd s fit (fun x => G.rise (t+(x-center A W)))] at pf
  exact pf

end BHPT.AtomPrep.PinSample.Meter.Card
