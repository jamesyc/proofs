module
public import BHPT.EdgeFibreMoment

@[expose] public section

/-! The joint upper tail for sparse, nonnegative physical receipts.
Large hub fibres incur their *mean* rather than their number of pins.
The probability space is exactly that of the other pin tests. -/
namespace BHPT.AtomPrep.PinSample.Meter.Block
open Coins Nibble
variable {α : Type} [DecidableEq α]

theorem predicted_add (b : Block α) (S : List (Block α)) :
    predicted (b::S)=b.subtotal+predicted S := rfl

private theorem extend_price {x y : Rat} (x0 : 0≤x) (ey : y≤1/2) :
    (1+2*y)*(1+x)≤1+2*(x+y) := by
  have := Rat.mul_le_mul_of_nonneg_right ey x0
  grind

def sparsePrice (l d : Rat) := 4*l*l*d

private theorem sparse_step (G : Grid) (b : Block α) (S : List (Block α))
    (cl : Cleared b.shifts G.k) {d : Rat} (rc : b.Receipt d) (sm : G.l*d≤1/2)
    {y : Rat} (y0 : 0≤y)
    (tail : jointMean (source S) (fun L => G.rise (sample S L-predicted S))≤y) :
    jointMean (source (b::S)) (fun L => G.rise (sample (b::S) L-predicted (b::S)))≤
      y*(1+sparsePrice G.l d*b.subtotal) := by
  let Z := fun u => jointMean (source S)
    (fun L => G.rise (sample (b::S) (u::L)-predicted (b::S)))
  have point (u : List α) (m : b.row.Legal u) :
      Z u≤y*G.rise (Card.eval b.entries u-b.subtotal) := by
    have split (L : List (List α)) :
        G.rise (sample (b::S) (u::L)-predicted (b::S))=
        G.rise (Card.eval b.entries u-b.subtotal)*G.rise (sample S L-predicted S) := by
      rw [Rat.mul_comm,←G.shift _ _ (shifted G cl m).1,sample,predicted_add]
      congr 1
      grind
    unfold Z
    simp only [split]
    rw [joint_scale,Rat.mul_comm y]
    exact Rat.mul_le_mul_of_nonneg_left tail (Rat.le_of_lt (G.rise_pos _))
  have w := uniform_mono b.row.distinct b.row.enough (f:=Z)
    (g:=fun u => y*G.rise (Card.eval b.entries u-b.subtotal)) (fun u a n s => point u ⟨a,n,s⟩)
  rw [uniform_scale] at w
  exact Rat.le_trans w (Rat.mul_le_mul_of_nonneg_left (receipt_moment G rc sm cl) y0)

theorem sparse_moment (G : Grid) (S : List (Block α)) {d : Rat} (d0 : 0≤d)
    (sm : G.l*d≤1/2) (rc : ∀ b∈S,b.Receipt d)
    (cl : Cleared (S.flatMap shifts) G.k) (pay : sparsePrice G.l d*predicted S≤1/2) :
    0≤predicted S ∧
    jointMean (source S) (fun L => G.rise (sample S L-predicted S))≤
      1+2*(sparsePrice G.l d*predicted S) := by
  induction S with
  | nil =>
    change 0≤(0:Rat) ∧ G.rise (0-0)≤1+2*(sparsePrice G.l d*0)
    simp only [Rat.sub_self,G.zero,Rat.mul_zero,Rat.add_zero,Rat.le_refl,and_self]
  | cons b S ih =>
    have pc := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0:Rat)≤4) G.l0) G.l0) d0
    change 0≤sparsePrice G.l d at pc
    have br := rc b List.mem_cons_self
    have b0 := (subtotal_range br).1
    have x0 := Rat.mul_nonneg pc b0
    rw [predicted_add,Rat.mul_add] at pay
    have yp : sparsePrice G.l d*predicted S≤1/2 := by grind
    rw [List.flatMap_cons] at cl
    have tc : Cleared (S.flatMap shifts) G.k := fun x m => cl x (List.mem_append_right _ m)
    have bc : Cleared b.shifts G.k := fun x m => cl x (List.mem_append_left _ m)
    obtain ⟨s0,tail⟩ := ih (fun a m => rc a (List.mem_cons_of_mem _ m)) tc yp
    have y0 := Rat.mul_nonneg pc s0
    have step := sparse_step G b S bc br sm (by have := y0; grind) tail
    rw [predicted_add,Rat.mul_add]
    exact ⟨Rat.add_nonneg b0 s0,Rat.le_trans step (extend_price x0 yp)⟩

theorem sparse_upper (S : List (Block α)) (q : TailScale) {d : Rat} (d0 : 0≤d)
    (sm : q.scale*d≤1/2) (rc : ∀ b∈S,b.Receipt d)
    (pay : sparsePrice q.scale d*predicted S≤1/2) :
    jointMean (source S)
      (fun L => indicator (decide (q.error≤sample S L-predicted S)))≤q.loss := by
  obtain ⟨k,k0,clear⟩ := finite_clear ((q.error/(q.order:Rat))::S.flatMap shifts)
  let G : Grid := ⟨k,k0,q.scale,q.scale0⟩
  have unit : G.accurate (q.error/(q.order:Rat)) := clear _ List.mem_cons_self
  have mi := (sparse_moment G S d0 sm rc
    (fun x m => clear _ (List.mem_cons_of_mem _ m)) pay).2
  apply q.resolve_bound
  rw [←joint_scale]
  refine Rat.le_trans (joint_mono (fun L _ => G.indicator_bound q rfl unit _)) (Rat.le_trans mi ?_)
  change 1+2*(sparsePrice q.scale d*predicted S)≤2
  grind

end BHPT.AtomPrep.PinSample.Meter.Block
