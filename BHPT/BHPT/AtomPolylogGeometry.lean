module
public import BHPT.AtomBallBounds

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

/-- A real arithmetic library is unnecessary for the geometric
subpolynomial bound. Bin the variable by its dyadic logarithm and
dominate one linear expression in that bin number. -/
def powDominanceCutoff (C j : Nat) : Nat :=
  2^(2*(C+j+1)+2)

theorem two_pow_dominates_from_cutoff (C j : Nat) :
    ∀ u≥powDominanceCutoff C j,C*(u+1)^j≤2^u := by
  let m := C+j+1
  let r₀ := 2*m+2
  have mC : C≤m+1 := by dsimp [m]; omega
  have mj : j≤m+1 := by dsimp [m]; omega
  have m1 : 1≤m+1 := by omega
  have base : C+(r₀+1)*j≤2^r₀ := by
    have rr : r₀+1≤3*(m+1) := by dsimp [r₀]; omega
    have h := Nat.mul_le_mul rr mj
    have e : (3*(m+1))*(m+1)=3*((m+1)*(m+1)) := Nat.mul_assoc ..
    rw [e] at h
    have ar := Nat.mul_le_mul_left (m+1) m1
    rw [Nat.mul_one] at ar
    have p : m+1≤2^m := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
    have q := Nat.mul_le_mul_left 4 (Nat.mul_le_mul p p)
    have eq : 2^r₀=4*((2^m)*(2^m)) := by
      dsimp [r₀]
      rw [show 2*m=m+m by omega,Nat.pow_add,Nat.pow_add,Nat.mul_comm _ (2^2)]
    rw [eq]
    omega
  intro u uh
  change 2^r₀≤u at uh
  have u0 : u≠0 := by have h := Nat.pow_pos (a := 2) (n := r₀) (by decide); omega
  let r := u.log2
  have rN : r₀≤r := (Nat.le_log2 u0).mpr uh
  let t := r-r₀
  have rt : r=r₀+t := by dsimp [t]; omega
  have et : t+1≤2^t := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := t))
  have Jl : j≤2^r₀ := by
    have q := Nat.mul_le_mul_right j (show 1≤r₀+1 by omega)
    rw [Nat.one_mul] at q
    omega
  have grown : C+(r+1)*j≤2^r := by
    have v := Nat.mul_le_mul_left (2^r₀) et
    have w := Nat.mul_le_mul_left t Jl
    have e : C+(r+1)*j=C+(r₀+1)*j+t*j := by
      rw [rt,show r₀+t+1=r₀+1+t by omega,Nat.add_mul,←Nat.add_assoc]
    rw [e,rt,Nat.pow_add]
    apply Nat.le_trans _ v
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (2^r₀) t]
    omega
  have uppl : u+1≤2^(r+1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have c : C≤2^C := Nat.le_of_lt Nat.lt_two_pow_self
  have g := Nat.mul_le_mul c (Nat.pow_le_pow_left uppl j)
  rw [←Nat.pow_mul,←Nat.pow_add] at g
  have a : 2^(C+(r+1)*j)≤2^u :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans grown (Nat.log2_self_le u0))
  exact Nat.le_trans g a

theorem two_pow_eventually_dominates (C j : Nat) :
    ∃ u₀ : Nat,∀ u≥u₀,C*(u+1)^j≤2^u :=
  ⟨powDominanceCutoff C j,two_pow_dominates_from_cutoff C j⟩

def loglogCutoff (C j : Nat) : Nat := 2^(2^(powDominanceCutoff C j))

theorem loglog_polynomial_below (C j : Nat) :
    ∀ n≥loglogCutoff C j,C*(n.log2.log2+1)^j≤n.log2 := by
  let u₀ := powDominanceCutoff C j
  intro n hn
  change 2^(2^u₀)≤n at hn
  have n0 : n≠0 := by have h := Nat.pow_pos (a := 2) (n := 2^u₀) (by decide); omega
  have a := (Nat.le_log2 n0).mpr hn
  have p : 0<2^u₀ := Nat.pow_pos (by decide)
  have a0 : n.log2≠0 := by omega
  have b := (Nat.le_log2 a0).mpr a
  exact Nat.le_trans (two_pow_dominates_from_cutoff C j n.log2.log2 b) (Nat.log2_self_le a0)

theorem loglog_polynomial_fits_log (C j : Nat) :
    ∃ n₀ : Nat,∀ n≥n₀,C*(n.log2.log2+1)^j≤n.log2 :=
  ⟨loglogCutoff C j,loglog_polynomial_below C j⟩

/-- The actual fixed hub-incidence ball has power k at most n
whenever its log-degree and depth have the advertised
polylogarithmic product. Arbitrary k is fixed before the order. -/
def incidenceBallCutoff (C j : Nat) : Nat := loglogCutoff C j+1

theorem incidence_ball_small_from_cutoff (C j k : Nat) :
    ∀ n≥incidenceBallCutoff C j,∀ {α : Type} (edge : α→List α) (Δ r d : Nat) (x : α),
      (∀ y,(edge y).length≤Δ) → Δ+1≤2^d →
      d*r*k≤C*(n.log2.log2+1)^j →
      ((walkBall edge r x).length)^k≤n := by
  intro n hn α edge Δ r d x cap deg z
  change loglogCutoff C j+1≤n at hn
  have u : ((walkBall edge r x).length)^k≤((Δ+1)^r)^k :=
    Nat.pow_le_pow_left (walk_ball_length edge Δ cap r x) _
  have v : ((Δ+1)^r)^k≤((2^d)^r)^k :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left deg _) _
  rw [←Nat.pow_mul (2:Nat),←Nat.pow_mul (2:Nat)] at v
  have q : (2:Nat)^(d*r*k)≤2^n.log2 :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans z (loglog_polynomial_below C j n (by omega)))
  exact Nat.le_trans (Nat.le_trans u v) (Nat.le_trans q (Nat.log2_self_le (by omega)))

theorem eventual_incidence_ball_small (C j k : Nat) :
    ∃ n₀ : Nat,∀ n≥n₀,∀ {α : Type} (edge : α→List α) (Δ r d : Nat) (x : α),
      (∀ y,(edge y).length≤Δ) → Δ+1≤2^d →
      d*r*k≤C*(n.log2.log2+1)^j →
      ((walkBall edge r x).length)^k≤n :=
  ⟨incidenceBallCutoff C j,incidence_ball_small_from_cutoff C j k⟩

end BHPT.AtomPrep.PinMerge
