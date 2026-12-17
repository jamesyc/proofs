module
public import BHPT.CoinConditional

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

def Reads (A : List α) (F : (α→Bool)→Rat) : Prop :=
  ∀ ω σ,(∀ a∈A,ω a=σ a)→F ω=F σ

theorem overlay_left_read {A P : List α} {F : (α→Bool)→Rat}
    (Freads : Reads A F) (sub : A ⊆ P) (ω σ : α→Bool) :
    F (overlay P ω σ)=F ω := by
  apply Freads
  intro a h
  simp only [overlay,ite_eq_left (sub h)]

theorem overlay_right_read {B P : List α} {G : (α→Bool)→Rat}
    (Greads : Reads B G) (disj : ∀ a∈B,a∉P) (ω σ : α→Bool) :
    G (overlay P ω σ)=G σ := by
  apply Greads
  intro a h
  simp only [overlay,ite_eq_right (disj a h)]

/-- Two arbitrary finite tests factor only when their read addresses
are disjoint. The hypotheses are about actual read sets, not zero
covariance or locality guessed from the nominal test names. -/
theorem disjoint_reads_product (p : α→Rat) (L A B : List α) (nd : L.Nodup)
    (inc : A ⊆ L) (disj : ∀ a∈B,a∉A) (F G : (α→Bool)→Rat)
    (readF : Reads A F) (readG : Reads B G) :
    expectation p L (fun w => F w*G w)=expectation p L F*expectation p L G := by
  let keep a := decide (a∈A)
  let P := L.filter keep
  let Z := L.filter (fun a => !(keep a))
  have ap : A ⊆ P := by intro a ha; exact List.mem_filter.mpr ⟨inc ha,decide_eq_true ha⟩
  have dp : ∀ a∈B,a∉P := by
    intro a ab ap'
    exact disj a ab (of_decide_eq_true (List.mem_filter.mp ap').2)
  have i (H : (α→Bool)→Rat) : expectation p L H=
      expectation p P (fun w => expectation p Z (fun z => H (overlay P w z))) :=
    expectation_cond p L nd keep H
  have f1 (w : α→Bool) : (fun z => F (overlay P w z))=(fun _ => F w) :=
    funext (fun z => overlay_left_read readF ap w z)
  have g1 (w : α→Bool) : (fun z => G (overlay P w z))=G :=
    funext (fun z => overlay_right_read readG dp w z)
  have ff : expectation p L F=expectation p P F := by
    rw [i]
    simp only [f1,exp_const]
  have gg : expectation p L G=expectation p Z G := by
    rw [i]
    simp only [g1,exp_const]
  rw [i,ff,gg]
  have prod (w : α→Bool) :
      (fun z => F (overlay P w z)*G (overlay P w z))=(fun z => F w*G z) := by
    funext z
    rw [overlay_left_read readF ap,overlay_right_read readG dp]
  simp only [prod,exp_scale]
  have c : (fun w => F w*expectation p Z G)=(fun w => expectation p Z G*F w) :=
    funext (fun w => Rat.mul_comm _ _)
  rw [c,exp_scale,Rat.mul_comm]

end BHPT.Coins
