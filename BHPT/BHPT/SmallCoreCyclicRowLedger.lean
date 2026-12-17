module
public import BHPT.SmallCoreCyclicCongruence

@[expose] public section

/-! VL §8 uses a nonnegative quotient; Mixed §7 uses the signed
difference from the preliminary rounded rows. They use one cycle. -/
namespace BHPT.SmallCore.SafePairs.Native
variable {l b : Nat}

private theorem sum_int_add (L : List α) (f g : α→Int) :
    (L.map (fun i => f i+g i)).sum=(L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_int_sub (L : List α) (f g : α→Int) :
    (L.map (fun i => f i-g i)).sum=(L.map f).sum-(L.map g).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_int_mul (L : List α) (f : α→Int) (b : Int) :
    (L.map (fun i => b*f i)).sum=b*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem sum_int_cast (L : List α) (f : α→Nat) :
    (L.map (fun i => (f i:Int))).sum=((L.map f).sum:Int) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih,Int.natCast_add]

theorem int_series_sub (f g : Fin l→Int) :
    intSeries (fun i => f i-g i)=intSeries f-intSeries g :=
  sum_int_sub _ _ _

theorem int_series_mul (b : Int) (f : Fin l→Int) :
    intSeries (fun i => b*f i)=b*intSeries f :=
  sum_int_mul _ _ _

theorem int_series_cast (f : Fin l→Nat) :
    intSeries (fun i => (f i:Int))=(Series f:Int) := by
  rw [Orientation.series_map]
  exact sum_int_cast _ _

abbrev differences (T C : Fin l→Nat) : Fin l→Int := fun i => (T i:Int)-(C i:Int)

def choose_from_mass (T C : Fin l→Nat) (b0 : 0<b)
    (total : Series T=Series C+l*(b*b)) : CycleChoice (differences T C) b :=
  choose_cycle _ b0 (by
    rw [int_series_sub,int_series_cast,int_series_cast,total,Int.natCast_add,
      Int.natCast_mul,Int.natCast_mul]
    have f : ((Series C:Nat):Int)+(l:Int)*((b:Int)*(b:Int))-(Series C:Int)=
        (b:Int)*((l:Int)*(b:Int)) := by
      rw [Int.mul_left_comm (l:Int)]
      omega
    rw [f,Int.mul_emod_right])

namespace CycleChoice
variable {T C : Fin l→Nat} (A : CycleChoice (differences T C) b)

def remaining (i : Fin l) : Nat := T i-A.debit i

theorem remaining_add (fits : ∀ i,A.debit i≤T i) (i : Fin l) :
    A.remaining i+A.debit i=T i := Nat.sub_add_cancel (fits i)

theorem remaining_total (fits : ∀ i,A.debit i≤T i)
    (total : Series T=Series C+l*(b*b)) :
    Series A.remaining=Series C := by
  have h : Series A.remaining+Series A.debit=Series T := by
    rw [←series_add]
    have e : (fun i => A.remaining i+A.debit i)=T := funext (A.remaining_add fits)
    rw [e]
  rw [A.total_debit,total] at h
  omega

theorem remaining_mod (fits : ∀ i,A.debit i≤T i) (i : Fin l) :
    ((A.remaining i:Int)-(C i:Int)) % (b:Int)=0 := by
  unfold remaining
  rw [Int.natCast_sub (fits i),show (T i:Int)-(A.debit i:Int)-(C i:Int)=
      differences T C i-(A.debit i:Int) by unfold differences; omega,
    Int.sub_emod,A.debit_congruent,Int.sub_self,Int.zero_emod]

def correction (i : Fin l) : Int := ((A.remaining i:Int)-(C i:Int))/(b:Int)

theorem correction_exact (fits : ∀ i,A.debit i≤T i) (i : Fin l) :
    (b:Int)*A.correction i=(A.remaining i:Int)-(C i:Int) :=
  Int.mul_ediv_cancel_of_emod_eq_zero (A.remaining_mod fits i)

theorem correction_total (b0 : 0<b) (fits : ∀ i,A.debit i≤T i)
    (total : Series T=Series C+l*(b*b)) :
    intSeries A.correction=0 := by
  have h : intSeries (fun i => (b:Int)*A.correction i)=
      intSeries (fun i => (A.remaining i:Int)-(C i:Int)) :=
    congrArg intSeries (funext (A.correction_exact fits))
  rw [int_series_mul,int_series_sub,int_series_cast,int_series_cast,
    A.remaining_total fits total,Int.sub_self] at h
  have bn : (b:Int)≠0 := by omega
  exact (Int.mul_eq_zero.mp h).resolve_left bn

end CycleChoice

/-- In VL, C records b times the intended number of noncycle shares;
integrality is tested by using differences from zero, not from C. -/
theorem vl_cycle {J : Nat} (T : Fin l→Nat) (b0 : 0<b)
    (room : ∀ i,2*(b*b)≤T i)
    (total : Series T=l*(b*b)+J*(b*b)) :
    ∃ A : CycleChoice (differences T (fun _ => 0)) b, ∃ w : Fin l→Nat,
      (∀ i,T i=b*w i+A.debit i) ∧ Series w=J*b := by
  let D := differences T (fun _ => 0)
  have all : intSeries D % (b:Int)=0 := by
    unfold D differences
    simp only [Int.natCast_zero,Int.sub_zero]
    rw [int_series_cast,total,←Nat.add_mul,Int.natCast_mul,Int.natCast_mul,
      Int.mul_comm (b:Int) (b:Int),←Int.mul_assoc]
    exact Int.mul_emod_left _ _
  let A := choose_cycle D b0 all
  have fits (i : Fin l) : A.debit i≤T i := Nat.le_trans (A.debit_two_square i) (room i)
  let w (i : Fin l) := A.remaining i / b
  have exactW (i : Fin l) : b*w i=A.remaining i := by
    have md := A.remaining_mod fits i
    simp only [Int.natCast_zero,Int.sub_zero] at md
    rw [←Int.natCast_emod,Int.natCast_eq_zero] at md
    simpa only [w,Nat.mul_comm b] using Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero md)
  have rows (i : Fin l) : T i=b*w i+A.debit i := by
    rw [exactW,A.remaining_add fits]
  have h : Series T=b*Series w+l*(b*b) := by
    rw [show T=(fun i => b*w i+A.debit i) from funext rows,series_add,series_mul,A.total_debit]
  rw [total,Nat.mul_left_comm J b b] at h
  have eq : b*(J*b)=b*Series w := by omega
  exact ⟨A,w,rows,(Nat.eq_of_mul_eq_mul_left b0 eq).symm⟩

/-- Mixed gets the signed row corrections after the very same cycle
payment. No positivity assumption is made on the preliminary error. -/
theorem mixed_cycle (T C : Fin l→Nat) (b0 : 0<b)
    (room : ∀ i,2*(b*b)≤T i)
    (total : Series T=Series C+l*(b*b)) :
    ∃ A : CycleChoice (differences T C) b,
      (∀ i,A.debit i≤T i) ∧ Series A.remaining=Series C ∧
      (∀ i,(b:Int)*A.correction i=(A.remaining i:Int)-(C i:Int)) ∧
      intSeries A.correction=0 := by
  let A := choose_from_mass T C b0 total
  have fits (i : Fin l) : A.debit i≤T i := Nat.le_trans (A.debit_two_square i) (room i)
  exact ⟨A,fits,A.remaining_total fits total,A.correction_exact fits,A.correction_total b0 fits total⟩

end BHPT.SmallCore.SafePairs.Native
