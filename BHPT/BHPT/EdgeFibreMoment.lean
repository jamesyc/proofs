module
public import BHPT.AtomDecompVphysical

@[expose] public section

/-! A fixed physical edge only reads a pin word at its two
endpoints.  A whole ordered injection, not each of its many
positions, is a single jump. For a nonnegative receipt bounded
by d its second moment costs d times its actual conditional mean.
No independence inside one fibre is required. -/
namespace BHPT.AtomPrep.PinSample.Meter.Block
open Coins Nibble
variable {α : Type}

/-- The bound is on actual legal words, not the sum of the maxima
of all their entries. -/
def Receipt (b : Block α) (d : Rat) : Prop :=
  ∀ u,b.row.Legal u→0≤Card.eval b.entries u ∧ Card.eval b.entries u≤d

private def words (A : List α) : Nat→List (List α)
  | 0 => [[]]
  | n+1 => A.flatMap (fun x => (words A n).map (x::·))

private theorem word_mem (A u : List α) (ok : u⊆A) :
    u∈words A u.length := by
  induction u with
  | nil => simp [words]
  | cons a u ih =>
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨a,ok List.mem_cons_self,
      List.mem_map.mpr ⟨u,ih (fun _ m => ok (List.mem_cons_of_mem _ m)),rfl⟩⟩

private theorem affine (G : Grid) {a m d : Rat} (a0 : 0≤a) (ad : a≤d)
    (m0 : 0≤m) (md : m≤d) (sm : G.l*d≤1/2)
    (pa : G.accurate (a-m)) (na : G.accurate (m-a)) :
    G.rise (a-m)≤(1-G.l*m+2*G.l*G.l*d*m)+(G.l+2*G.l*G.l*d)*a := by
  have hi : G.rise (a-m)≤1+G.l*(a-m)+burn G.l (a-m) := by
    by_cases e : m≤a
    · exact G.quadratic pa pa (by grind)
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind : a-m≤d) G.l0) sm) ⟨by grind,Rat.le_refl⟩
    · rw [show burn G.l (a-m)=burn G.l (m-a) by unfold burn; grind]
      exact G.quadratic pa na (by grind)
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind : m-a≤d) G.l0) sm) ⟨by grind,by grind⟩
  have sq : (a-m)*(a-m)≤d*(a+m) := by
    have := Rat.mul_le_mul_of_nonneg_left ad a0
    have := Rat.mul_le_mul_of_nonneg_left md m0
    have := Rat.mul_nonneg a0 m0
    grind
  have q := Rat.mul_le_mul_of_nonneg_left sq
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) G.l0) G.l0)
  unfold burn at hi
  grind

variable [DecidableEq α]

def subtotal (b : Block α) := Card.center b.row.bank b.entries

def shifts (b : Block α) :=
  (words b.row.bank b.row.need).flatMap (fun u =>
    [Card.eval b.entries u-b.subtotal, b.subtotal-Card.eval b.entries u])

theorem shifted (G : Grid) {b : Block α} (cl : Cleared b.shifts G.k) {u : List α}
    (ok : b.row.Legal u) :
    G.accurate (Card.eval b.entries u-b.subtotal) ∧
    G.accurate (b.subtotal-Card.eval b.entries u) := by
  have wm : u∈words b.row.bank b.row.need := ok.1 ▸ word_mem b.row.bank u ok.2.2
  exact ⟨cl _ (List.mem_flatMap.mpr ⟨u,wm,List.mem_cons_self⟩),
         cl _ (List.mem_flatMap.mpr ⟨u,wm,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

theorem subtotal_range {b : Block α} {d : Rat} (rc : b.Receipt d) :
    0≤b.subtotal ∧ b.subtotal≤d := by
  have p := uniform_mono b.row.distinct b.row.enough (f:=fun _ => 0) (g:=Card.eval b.entries)
    (fun u e n m => (rc u ⟨e,n,m⟩).1)
  have q := uniform_mono b.row.distinct b.row.enough (f:=Card.eval b.entries) (g:=fun _ => d)
    (fun u e n m => (rc u ⟨e,n,m⟩).2)
  rw [uniform_const] at p q
  rw [subtotal,Card.center,b.exact_size]
  exact ⟨p,q⟩

theorem receipt_moment (G : Grid) {b : Block α} {d : Rat} (rc : b.Receipt d)
    (sm : G.l*d≤1/2) (cl : Cleared b.shifts G.k) :
    takeMean b.row.bank b.row.need (fun u => G.rise (Card.eval b.entries u-b.subtotal)) ≤
      1+4*G.l*G.l*d*b.subtotal := by
  have r := subtotal_range rc
  have q := uniform_mono b.row.distinct b.row.enough
    (f:=fun u => G.rise (Card.eval b.entries u-b.subtotal))
    (g:=fun u => (1-G.l*b.subtotal+2*G.l*G.l*d*b.subtotal)+
      (G.l+2*G.l*G.l*d)*Card.eval b.entries u) (fun u e n m => by
        have hit := rc u ⟨e,n,m⟩
        have pay := shifted G cl ⟨e,n,m⟩
        exact affine G hit.1 hit.2 r.1 r.2 sm pay.1 pay.2)
  rw [uniform_add,uniform_const,uniform_scale,show takeMean b.row.bank b.row.need
    (Card.eval b.entries)=b.subtotal by rw [subtotal,Card.center,b.exact_size]] at q
  exact Rat.le_trans q (by grind)

end BHPT.AtomPrep.PinSample.Meter.Block
