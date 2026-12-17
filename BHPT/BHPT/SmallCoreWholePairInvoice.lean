module
public import BHPT.SmallCorePhysicalPairDamage
public import BHPT.SmallCoreRoundedRows

@[expose] public section

/-! A stable native pair choice gives literal integer shares and a
single measured first-side damage bill per original unordered pair. -/
namespace BHPT.SmallCore.SafePairs.Native
open ComplementaryFlow

variable {v : Nat} (H : Graph v) {q : Fin H.edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (S : (nativeShares H q lo hi).Choice)

noncomputable def originalIndex (e : Edge v) (em : e∈H.edges) : Fin H.edges.length :=
  Classical.choose (List.mem_iff_get.mp em)

theorem gets_originalIndex (e : Edge v) (em : e∈H.edges) :
    H.edges.get (originalIndex H e em)=e :=
  Classical.choose_spec (List.mem_iff_get.mp em)

theorem index_exact (e : Fin H.edges.length) :
    originalIndex H (H.edges.get e) (List.get_mem ..)=e := by
  apply Fin.ext
  exact H.nodup.getElem_inj.mp (gets_originalIndex H _ (List.get_mem H.edges e))

noncomputable def invoice (b : Nat) : PairShares v := by
  classical
  exact fun e i => if h : e∈H.edges then
    if i=e.low then S.lowRound b (originalIndex H e h)
    else if i=e.high then S.highRound b (originalIndex H e h) else 0
    else if i=e.low then b/2 else if i=e.high then b-b/2 else 0

theorem invoice_low (b : Nat) (e : Edge v) (em : e∈H.edges) :
    invoice H S b e e.low=S.lowRound b (originalIndex H e em) := by
  unfold invoice
  rw [dite_eq_left em,ite_eq_left rfl]

theorem invoice_high (b : Nat) (e : Edge v) (em : e∈H.edges) :
    invoice H S b e e.high=S.highRound b (originalIndex H e em) := by
  unfold invoice
  rw [dite_eq_left em,ite_eq_right e.low_ne_high.symm,ite_eq_left rfl]

theorem invoice_complement (b : Nat) (e : Edge v) :
    invoice H S b e e.low+invoice H S b e e.high=b := by
  by_cases em : e∈H.edges
  · rw [invoice_low H S b e em,invoice_high H S b e em,S.rounded_complement]
  · unfold invoice
    simp only [dite_eq_right em,ite_eq_right e.low_ne_high.symm,ite_true]
    omega

theorem invoice_off (b : Nat) (e : Edge v) (i : Fin v) (h : ¬endpoint e i) :
    invoice H S b e i=0 := by
  have a : i≠e.low := fun t => h (.inl t)
  have c : i≠e.high := fun t => h (.inr t)
  unfold invoice
  split <;> rfl

noncomputable def debitInvoice (missing : Edge v→Nat) : PairShares v := by
  classical
  exact fun e i => if m : e∈H.edges then
    if i=(if S.firstLow (originalIndex H e m) then e.low else e.high) then missing e else 0
    else 0

theorem debitInvoice_total (missing : Edge v→Nat) (e : Edge v) (em : e∈H.edges) :
    debitInvoice H S missing e e.low+debitInvoice H S missing e e.high=missing e := by
  unfold debitInvoice
  rw [dite_eq_left em,dite_eq_left em]
  by_cases di : S.firstLow (originalIndex H e em)
  · rw [ite_eq_left di,ite_eq_left rfl,ite_eq_right e.low_ne_high.symm,Nat.add_zero]
  · rw [ite_eq_right di,ite_eq_right e.low_ne_high,ite_eq_left rfl,Nat.zero_add]

theorem debitInvoice_off (missing : Edge v→Nat) (e : Edge v) (i : Fin v)
    (h : ¬endpoint e i) : debitInvoice H S missing e i=0 := by
  have a : i≠e.low := fun t => h (.inl t)
  have c : i≠e.high := fun t => h (.inr t)
  unfold debitInvoice
  split
  · split
    · rfl
    · rfl
  · rfl

end BHPT.SmallCore.SafePairs.Native

namespace BHPT.SmallCore.ComplementaryFlow
open SafePairs SafePairs.Native
variable {v : Nat}

private theorem row_sum_swap (A : List α) (B : List β) (f : α→β→Nat) :
    mass A (fun a => mass B (f a))=mass B (fun b => mass A (fun a => f a b)) := by
  induction A with
  | nil =>
    change 0=mass B (fun _ => 0)
    rw [mass_const,Nat.zero_mul]
  | cons a A ih =>
    change mass B (f a)+mass A (fun a => mass B (f a))=
      mass B (fun b => f a b+mass A (fun a => f a b))
    rw [mass_add,ih]

private theorem atTwo (e : Edge v) (f : Fin v→Nat)
    (off : ∀ i,¬endpoint e i→f i=0) : mass (List.finRange v) f=f e.low+f e.high := by
  have fn : f=fun i => (if i∈[e.low] then f e.low else 0)+(if i∈[e.high] then f e.high else 0) := by
    funext i
    by_cases a : i=e.low
    · subst i
      simp [e.low_ne_high]
    · by_cases h : i=e.high
      · subst i
        simp [e.low_ne_high.symm]
      · simp [off i (fun x => x.elim a h),a,h]
  conv => lhs; rw [fn]
  rw [mass_add,SmallCore.RegularGreedy.indicator_mass [e.low] (by simp),
    SmallCore.RegularGreedy.indicator_mass [e.high] (by simp)]
  simp

theorem whole_invoice (H : Graph v) (b : Nat) (w h : PairShares v)
    (used : ∀ e∈H.edges,∀ i,h e i≤b*w e i)
    (comp : ∀ e∈H.edges,w e e.low+w e e.high=b)
    (off : ∀ e i,¬endpoint e i→w e i=0) :
    mass (List.finRange v) (rowBill H b w h) + mass H.edges (fun e => h e e.low+h e e.high)=
      H.edges.length*(b*b) := by
  unfold rowBill
  rw [row_sum_swap]
  have both : (fun e : Edge v => mass (List.finRange v) (pairBill b w h e))=
      (fun e => pairBill b w h e e.low+pairBill b w h e e.high) := by
    funext e
    exact atTwo e _ (fun i h => by simp [pairBill,off e i h])
  rw [both,←mass_add]
  have eq : mass H.edges (fun e => (pairBill b w h e e.low+pairBill b w h e e.high)+
      (h e e.low+h e e.high))=mass H.edges (fun _ => b*b) := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro e em
    have left := Nat.sub_add_cancel (used e em e.low)
    have right := Nat.sub_add_cancel (used e em e.high)
    have z := congrArg (fun j : Nat => b*j) (comp e em)
    rw [Nat.mul_add] at z
    unfold pairBill
    omega
  rw [eq,mass_const,Nat.mul_comm]

/-- The first debit records only the actual missing count of each
original pair; there is no fictitious deletion on the second side. -/
theorem actual_rounded_invoice (H : Graph v) {q : Fin H.edges.length→Rat}
    {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1} (C : (nativeShares H q lo hi).Choice)
    (b : Nat) (missing : Edge v→Nat)
    (covered : ∀ e∈H.edges,∀ i,debitInvoice H C missing e i≤b*invoice H C b e i) :
    mass (List.finRange v) (rowBill H b (invoice H C b) (debitInvoice H C missing))+
      mass H.edges missing=H.edges.length*(b*b) := by
  have raw := whole_invoice H b (invoice H C b) (debitInvoice H C missing) covered
    (fun e _ => invoice_complement H C b e) (invoice_off H C b)
  have eq : mass H.edges (fun e => debitInvoice H C missing e e.low+
      debitInvoice H C missing e e.high)=mass H.edges missing := by
    unfold mass
    exact congrArg List.sum (List.map_congr_left (fun e h => debitInvoice_total H C missing e h))
  rwa [eq] at raw

end BHPT.SmallCore.ComplementaryFlow
