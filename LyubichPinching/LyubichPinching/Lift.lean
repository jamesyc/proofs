module
public import LyubichPinching.Statement

@[expose] public section
noncomputable section
open Set Real Metric
namespace LyubichPinching

@[simp] theorem ray_norm (x : ℝ) : ‖ray x‖ = 1 := Circle.norm_coe _
@[simp] theorem ray_zero : ray 0 = 1 := by simp [ray]
@[simp] theorem ray_turn : ray (2*π) = 1 := by simp [ray]
@[simp] theorem ray_pi : ray π = -1 := by simp [ray, Circle.coe_exp]
@[simp] theorem norm_polar (a s : ℝ) : ‖polar a s‖ = Real.exp s := by simp [polar]
@[simp] theorem polar_zero (a : ℝ) : polar a 0 = ray a := by simp [polar]

theorem ray_inj {a b : ℝ} (ha : a ∈ Ico 0 (2*π)) (hb : b ∈ Ico 0 (2*π))
    (h : ray a = ray b) : a = b :=
  Circle.exp_injOn_Ico (by simp) ha hb (Subtype.ext h)

def stop (t : ℝ) := 3*t + 2*π

/-- Arclength parametrization of the first five segments of (2.1). -/
def lift (t x : ℝ) : ℝ × ℝ :=
  if x ≤ 2*t then (0,x)
  else if x ≤ 2*t+π then (x-2*t,2*t)
  else if x ≤ 3*t+π then (π,4*t+π-x)
  else if x ≤ 2*t+2*π then (3*t+2*π-x,t)
  else (t,stop t-x)

private theorem glue {a : ℝ} {f g : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : f a = g a) :
    Continuous (fun x => if x ≤ a then f x else g x) := by
  apply Continuous.if _ hf hg
  intro x hx
  change x ∈ frontier (Iic a) at hx
  rw [frontier_Iic, mem_singleton_iff] at hx
  exact hx.symm ▸ h

variable {t : ℝ}

theorem cont_lift (ht : 0 < t) (hp : t < π) : Continuous (lift t) := by
  unfold lift
  apply glue (by fun_prop)
  · apply glue (by fun_prop)
    · apply glue (by fun_prop)
      · apply glue (by fun_prop) (by fun_prop)
        simp [stop]; grind
      simp [show 3*t+π ≤ 2*t+2*π by linarith]
      grind
    simp [show 2*t+π ≤ 3*t+π by linarith]
    ring
  simp [show 2*t ≤ 2*t+π by linarith]

theorem lift_bounds (ht : 0 < t) (hp : t < π) {x : ℝ} (hx : x ∈ Icc 0 (stop t)) :
    (lift t x).1 ∈ Icc 0 π ∧ (lift t x).2 ∈ Icc 0 (2*t) ∧
    ((lift t x).2 = 0 → x = 0 ∨ x = stop t) := by
  simp only [lift, stop, mem_Icc] at *
  split_ifs <;> simp only <;> grind

set_option maxHeartbeats 800000 in
theorem lift_inj (ht : 0 < t) (hp : t < π) : InjOn (lift t) (Icc 0 (stop t)) := by
  intro x hx y hy h
  simp only [lift, stop, mem_Icc] at *
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> grind

theorem lift_start (ht : 0 < t) : lift t 0 = (0,0) := by
  simp [lift, show 0 ≤ 2*t by linarith]

theorem lift_end (ht : 0 < t) (hp : t < π) : lift t (stop t) = (t,0) := by
  unfold lift stop
  split_ifs <;> simp only [Prod.mk.injEq] <;> grind

theorem lift_top {a : ℝ} (ha : a ∈ Icc 0 π) :
    lift t (2*t+a) = (a,2*t) := by
  unfold lift
  split_ifs <;> simp only [Prod.mk.injEq] <;> grind

def hair (t x : ℝ) := polar (lift t x).1 (lift t x).2
def rest (x : ℝ) := ray (2*π-x)
def H (t : ℝ) := hair t '' Icc 0 (stop t)
def C (t : ℝ) := rest '' Icc 0 (2*π-t)
def curve (t : ℝ) := H t ∪ C t

theorem ray_cont : Continuous ray := by
  unfold ray
  fun_prop

theorem top_mem (ht : 0 < t) {a : ℝ} (ha : a ∈ Icc 0 π) :
    polar a (2*t) ∈ H t := by
  refine ⟨2*t+a, ?_, by rw [hair, lift_top ha]⟩
  unfold stop
  rw [mem_Icc] at *
  constructor <;> linarith

theorem rest_mem {a : ℝ} (ha : a ∈ Icc t (2*π)) : ray a ∈ C t := by
  refine ⟨2*π-a, ?_, by simp [rest]⟩
  rw [mem_Icc] at *
  constructor <;> linarith

end LyubichPinching
