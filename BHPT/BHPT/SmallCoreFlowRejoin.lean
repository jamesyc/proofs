module
public import BHPT.SmallCoreFlowShares
public import BHPT.SmallCoreCyclicRowLedger

@[expose] public section

/-! The actual quantized noncycle bills, corrected by a physical
cycle payment and one simultaneous integral flow. -/
namespace BHPT.SmallCore.ComplementaryFlow
open SafePairs.Native

variable {l b u : Nat}
abbrev PairShares (l : Nat) := Edge l → Fin l → Nat

def pairBill (b : Nat) (w h : PairShares l) (e : Edge l) (i : Fin l) : Nat := b*w e i-h e i

def rowBill (H : Graph l) (b : Nat) (w h : PairShares l) (i : Fin l) : Nat :=
  mass H.edges (fun e => pairBill b w h e i)

def shiftShares (w : PairShares l) (f : Edge l→Fin l→Int) : PairShares l :=
  fun e i => ((w e i:Int)+f e i).toNat

theorem shifted_cast (w : PairShares l) (f : Edge l→Fin l→Int) {e : Edge l} {i : Fin l}
    (pos : 0≤(w e i:Int)+f e i) : (shiftShares w f e i:Int)=(w e i:Int)+f e i :=
  Int.toNat_of_nonneg pos

private theorem bills_shift (E : List (Edge l)) (b : Nat) (w h : PairShares l)
    (f : Edge l→Fin l→Int) (i : Fin l)
    (pos : ∀ e∈E,0≤(w e i:Int)+f e i)
    (pre : ∀ e∈E,h e i≤b*w e i) (post : ∀ e∈E,h e i≤b*shiftShares w f e i) :
    (mass E (fun e => pairBill b (shiftShares w f) h e i):Int)=
      (mass E (fun e => pairBill b w h e i):Int)+(b:Int)*signedMass E (fun e => f e i) := by
  induction E with
  | nil => simp [mass,signedMass]
  | cons e E ih =>
    have hi := ih (fun e h => pos e (List.mem_cons_of_mem _ h))
      (fun e h => pre e (List.mem_cons_of_mem _ h))
      (fun e h => post e (List.mem_cons_of_mem _ h))
    have a := pos e List.mem_cons_self
    have c := pre e List.mem_cons_self
    have d := post e List.mem_cons_self
    change ((pairBill b (shiftShares w f) h e i+mass E (fun e => pairBill b (shiftShares w f) h e i):Nat):Int)=
      ((pairBill b w h e i+mass E (fun e => pairBill b w h e i):Nat):Int)+
      (b:Int)*(f e i+signedMass E (fun e => f e i))
    rw [Int.natCast_add,Int.natCast_add,hi,Int.mul_add]
    simp only [pairBill,Int.natCast_sub c,Int.natCast_sub d,Int.natCast_mul,shifted_cast w f a,Int.mul_add]
    omega

structure CorrectedRows (H : Graph l) (T : Fin l→Nat) (b u : Nat)
    (w h : PairShares l) where
  cycle : CycleChoice (differences T (rowBill H b w h)) b
  shares : PairShares l
  range : ∀ e i,(w e i:Int)-(u:Int)≤(shares e i:Int) ∧
    (shares e i:Int)≤(w e i:Int)+(u:Int)
  contrary : ∀ e,shares e e.low+shares e e.high=b
  offPair : ∀ e i,¬endpoint e i→shares e i=0
  exact : ∀ i,rowBill H b shares h i+cycle.debit i=T i

theorem mixed_flow_rejoin (T : Fin l→Nat) (w h : PairShares l)
    (b0 : 0<b) (l4 : 4≤l) (room : ∀ i,2*(b*b)≤T i)
    (shares : ∀ e,w e e.low+w e e.high=b)
    (off : ∀ e i,¬endpoint e i→w e i=0 ∧ h e i=0)
    (margin : ∀ e i,endpoint e i→u≤w e i ∧ h e i≤b*(w e i-u))
    (total : Series T=Series (rowBill (withoutCycle l) b w h)+l*(b*b))
    (rate : Nat) (cutRoom : rate≤u*(l/2-2))
    (rowError : ∀ A : CycleChoice (differences T (rowBill (withoutCycle l) b w h)) b,
      (∀ i,A.debit i≤T i) → ∀ i,-(rate:Int)≤A.correction i ∧ A.correction i≤(rate:Int)) :
    Nonempty (CorrectedRows (withoutCycle l) T b u w h) := by
  let H := withoutCycle l
  obtain ⟨A,fit,_,exactA,totalA⟩ := mixed_cycle T (rowBill H b w h) b0 room total
  have sumA : signedMass (List.finRange l) A.correction=0 := totalA
  obtain ⟨f,range,cancel,fOff,row⟩ := complementary_rows H u rate A.correction l4
    without_cycle_degree cutRoom (rowError A fit) sumA
  have pos (e : Edge l) (i : Fin l) : 0≤(w e i:Int)+f e i := by
    by_cases y : endpoint e i
    · have le := (margin e i y).1
      have lb := (range e i).1
      omega
    · simp [fOff e i y]
  let w' := shiftShares w f
  have price (e : Edge l) (i : Fin l) : (w e i:Int)-(u:Int)≤(w' e i:Int) ∧
      (w' e i:Int)≤(w e i:Int)+(u:Int) := by
    rw [shifted_cast w f (pos e i)]
    have r := range e i
    omega
  have seats (e : Edge l) : w' e e.low+w' e e.high=b := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add,shifted_cast w f (pos e e.low),shifted_cast w f (pos e e.high)]
    have n := congrArg (fun s : Nat => (s:Int)) (shares e)
    rw [Int.natCast_add] at n
    have c := cancel e
    omega
  have post (e : Edge l) (i : Fin l) : h e i≤b*w' e i := by
    by_cases y : endpoint e i
    · have le := (margin e i y).1
      have cap := (margin e i y).2
      have lower := (price e i).1
      have comp : w e i-u≤w' e i := by omega
      exact Nat.le_trans cap (Nat.mul_le_mul_left _ comp)
    · simp [(off e i y).2]
  have pre (e : Edge l) (i : Fin l) : h e i≤b*w e i := by
    by_cases y : endpoint e i
    · exact Nat.le_trans (margin e i y).2 (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    · simp [(off e i y).2]
  refine ⟨⟨A,w',price,seats,?_,?_⟩⟩
  · intro e i y
    unfold w' shiftShares
    simp [(off e i y).1,fOff e i y]
  · intro i
    have q := bills_shift H.edges b w h f i (fun e _ => pos e i)
      (fun e _ => pre e i) (fun e _ => post e i)
    change (rowBill H b w' h i:Int)=(rowBill H b w h i:Int)+
      (b:Int)*signedMass H.edges (fun e => f e i) at q
    rw [row i,exactA i] at q
    have result : rowBill H b w' h i=A.remaining i := by omega
    rw [result,A.remaining_add fit]

end BHPT.SmallCore.ComplementaryFlow
