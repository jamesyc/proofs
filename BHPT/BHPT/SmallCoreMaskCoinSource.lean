module
public import BHPT.SmallCoreMaskReach
public import BHPT.SmallCoreSafePalette
public import BHPT.CoinSimultaneous

@[expose] public section

/-! Actual typed mask addresses and bounded test support. No term
can charge the same random address twice within one statistic. -/
namespace BHPT.SmallCore.MaskCoins
open SafePairs

abbrev Addr (b q : Nat) := Fin b × Fin q
def tape (b q : Nat) : List (Addr b q) := SafePairs.Native.wholeSlots (List.finRange b) q

theorem tape_nodup (b q : Nat) : (tape b q).Nodup :=
  SafePairs.Native.wholeSlots_nodup (List.nodup_finRange _) q

theorem tape_mem (a : Addr b q) : a∈tape b q := by
  exact List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩⟩

structure Check (b q : Nat) where
  terms : List (Coins.TestTerm (Addr b q))
  disjointRead : (terms.flatMap fun t => t.bits.map Prod.fst).Nodup
  readBudget : (terms.flatMap fun t => t.bits.map Prod.fst).length≤44*q
  weightCap : ∀ t∈terms,t.weight≤2

namespace Check
variable (C : Check b q)

def reads : List (Addr b q) := C.terms.flatMap fun t => t.bits.map Prod.fst

def readingWidth (a : Addr b q) : Rat := if a∈C.reads then 2 else 0

theorem inspected_length {α : Type} [DecidableEq α] (T : List (Coins.TestTerm α))
    (nd : (T.flatMap fun t => t.bits.map Prod.fst).Nodup) (a : α) :
    (T.filter fun t => t.inspects a).length ≤
      if a∈T.flatMap (fun t => t.bits.map Prod.fst) then 1 else 0 := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.flatMap_cons,List.filter_cons]
    have portions := List.nodup_append.mp nd
    have tail := ih portions.2.1
    by_cases h : a∈t.bits.map Prod.fst
    · have on := Coins.TestTerm.inspects_iff.mpr h
      have no : a∉T.flatMap (fun r => r.bits.map Prod.fst) := by
        intro twice
        exact portions.2.2 a h a twice rfl
      rw [ite_eq_left on,List.length_cons]
      rw [ite_eq_right no] at tail
      have both : a∈t.bits.map Prod.fst++T.flatMap (fun r => r.bits.map Prod.fst) := List.mem_append_left _ h
      rw [ite_eq_left both]
      omega
    · have off : ¬t.inspects a=true := fun g => h (Coins.TestTerm.inspects_iff.mp g)
      rw [ite_eq_right off]
      simp only [List.mem_append,h,false_or]
      exact tail

theorem sensitivity_bound (a : Addr b q) :
    Coins.sensitivity C.terms a≤C.readingWidth a := by
  have cap := inspected_length C.terms C.disjointRead a
  let n := if a∈C.reads then (1:Nat) else 0
  have h : (C.terms.filter fun t => t.inspects a).length≤n := cap
  have p := Coins.sensitivity_cardinal C.terms a (by decide : (0:Rat)≤2) C.weightCap h
  unfold readingWidth n at *
  by_cases x : a∈C.reads <;> simp [x,Rat.zero_mul,Rat.one_mul] at p ⊢ <;> exact p

def observed (negative : Bool) (ω : Addr b q→Bool) : Rat :=
  if negative then -(Coins.score C.terms ω) else Coins.score C.terms ω

theorem has_width (negative : Bool) (a : Addr b q) : Coins.HasWidth (C.observed negative) a (C.readingWidth a) := by
  intro ω
  have h := Coins.score_has_width C.terms a ω
  have p := C.sensitivity_bound a
  cases negative <;> simp only [observed,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem width_nonneg (a : Addr b q) : 0≤C.readingWidth a := by
  unfold readingWidth
  split <;> decide

theorem width_bound (a : Addr b q) : C.readingWidth a≤2 := by
  unfold readingWidth
  split <;> decide

theorem support_variance (scale : Rat) :
    (tape b q |>.map (fun a => 2*(scale*C.readingWidth a)*(scale*C.readingWidth a))).sum=
      (C.reads.length:Rat)*(2*(scale*2)*(scale*2)) := by
  let f := fun _ : Addr b q => 2*(scale*2)*(scale*2)
  have shape (a : Addr b q) :
      2*(scale*C.readingWidth a)*(scale*C.readingWidth a)=
        if a∈C.reads then f a else 0 := by
    by_cases h : a∈C.reads <;> simp [readingWidth,h,f,Rat.mul_zero]
  have p : ((tape b q).filter fun a => decide (a∈C.reads)).Perm C.reads :=
    (List.perm_ext_iff_of_nodup ((tape_nodup _ _).filter _) C.disjointRead).mpr
      (by
        intro a
        simp only [List.mem_filter,decide_eq_true_eq]
        exact ⟨fun h => h.2,fun h => ⟨tape_mem a,h⟩⟩)
  change rowMass (tape b q) _ = _
  rw [rowMass_congr _ _ _ (fun a _ => shape a)]
  have eq : rowMass (tape b q) (fun a => if a∈C.reads then f a else 0)=
      rowMass ((tape b q).filter fun a => decide (a∈C.reads)) f := by
    rw [rowMass_filter]
    simp only [decide_eq_true_eq]
  rw [eq,rowMass_perm p,rowMass_const,Rat.mul_comm]

theorem term_mean (σ : Rat) (t : Coins.TestTerm (Addr b q))
    (nd : (t.bits.map Prod.fst).Nodup) (yes : ∀ p∈t.bits,p.2=true) :
    Coins.expectation (fun _ => σ) (tape b q) t.score=t.weight*σ^t.bits.length := by
  unfold Coins.TestTerm.score
  rw [Coins.exp_scale,Coins.joint_event _ _ _ (tape_nodup b q) nd (fun _ _ => tape_mem _)]
  have e := List.map_congr_left (l:=t.bits) (f:=fun z =>
    Coins.prescribedWeight σ (some z.2)) (g:=fun _ => σ) (fun z hz => by rw [yes z hz]; rfl)
  rw [e]
  have h (L : List (Addr b q × Bool)) : (L.map fun _ => σ).prod=σ^L.length := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ,ih,Rat.mul_comm]
  rw [h]

end Check
end BHPT.SmallCore.MaskCoins
