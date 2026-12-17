module
public import BHPT.SmallCoreBlockOriginalLedger

@[expose] public section

/-! Exact load-cap arithmetic. Keep a vector of native incidence,
pending-child and leaf charges at each host. Each guard removes only
labels whose *prior* mass is over its threshold. -/
namespace BHPT.SmallCore.BlockEligibility.LoadCaps
open SafePairs

abbrev Bank (r b : Nat) := Fin r→Fin b→Nat

def total (B : Bank r b) (j : Fin r) : Nat :=
  mass (List.finRange b) (B j)

def overloaded (B : Bank r b) (j : Fin r) (cap : Nat) : List (Fin b) :=
  (List.finRange b).filter fun a => decide (cap<B j a)

theorem overloaded_iff (B : Bank r b) (j : Fin r) (cap : Nat) (a : Fin b) :
    a∈overloaded B j cap↔cap<B j a := by simp [overloaded,List.mem_finRange]

def guard (B : Bank r b) (active : List (Fin r)) (cap : Fin r→Nat) : List (Fin b) :=
  active.flatMap fun j => overloaded B j (cap j)

theorem guard_iff (B : Bank r b) (active : List (Fin r)) (cap : Fin r→Nat) (a : Fin b) :
    a∈guard B active cap↔∃ j∈active,cap j<B j a := by
  simp [guard,overloaded_iff]

theorem mass_monotone (L : List α) (f g : α→Nat) (h : ∀ x∈L,f x≤g x) :
    mass L f≤mass L g := DegreeLedger.sum_map_le _ _ _ h

theorem overload_count (B : Bank r b) (j : Fin r) (cap : Nat) :
    (overloaded B j cap).length≤total B j/(cap+1) := by
  have f := mass_monotone (overloaded B j cap) (fun _ => cap+1) (B j)
    (fun a ha => Nat.succ_le_of_lt ((overloaded_iff B j cap a).mp ha))
  rw [mass_const] at f
  have take := RegularGreedy.mass_split (List.finRange b) (fun a => decide (cap<B j a)) (B j)
  change mass (overloaded B j cap) (B j)+
    mass ((List.finRange b).filter (fun a => !decide (cap<B j a))) (B j)=total B j at take
  apply (Nat.le_div_iff_mul_le (by omega : 0<cap+1)).mpr
  rw [Nat.mul_comm]
  omega

theorem guard_count (B : Bank r b) (active : List (Fin r)) (cap budget : Fin r→Nat)
    (cost : ∀ j∈active,total B j≤budget j) :
    (guard B active cap).length≤mass active (fun j => budget j/(cap j+1)) := by
  unfold guard
  rw [List.length_flatMap]
  apply DegreeLedger.sum_map_le
  intro j jm
  exact Nat.le_trans (overload_count B j _) (Nat.div_le_div_right (cost j jm))

def updated (B : Bank r b) (a : Fin b) (v : Fin r→Nat) : Bank r b :=
  fun j x => B j x+(if x=a then v j else 0)

theorem selected_increment (B : Bank r b) (a : Fin b) (v : Fin r→Nat) (j : Fin r) :
    updated B a v j a=B j a+v j := by simp [updated]

theorem other_unmoved (B : Bank r b) (a x : Fin b) (v : Fin r→Nat) (j : Fin r) (diff : x≠a) :
    updated B a v j x=B j x := by simp [updated,diff]

theorem total_updated (B : Bank r b) (a : Fin b) (v : Fin r→Nat) (j : Fin r) :
    total (updated B a v) j=total B j+v j := by
  unfold total
  have e (x : Fin b) : updated B a v j x=
    B j x+(if a=x then v j else 0) := by simp [updated,eq_comm]
  have lift (u : Fin b→Nat) (g : Fin b→Nat) (same : ∀ x,u x=g x) :
      mass (List.finRange b) u=mass (List.finRange b) g :=
    congrArg _ (funext same)
  have point := RegularGreedy.indicator_mass [a] (by simp) (v j)
  simp only [List.mem_singleton,List.length_singleton,Nat.mul_one] at point
  have equal : (fun x : Fin b => if a=x then v j else 0)=
      (fun x => if x=a then v j else 0) := by funext x; simp [eq_comm]
  rw [lift _ _ e,mass_add,equal,point]

theorem kept_cap (B : Bank r b) (active : List (Fin r)) (cap jump : Fin r→Nat)
    (a : Fin b) (v : Fin r→Nat) (safe : a∉guard B active cap)
    (before : ∀ j∈active,∀ x,B j x≤cap j+jump j) (ceiling : ∀ j∈active,v j≤jump j) :
    ∀ j∈active,∀ x,updated B a v j x≤cap j+jump j := by
  intro j activeJ x
  by_cases h : x=a
  · subst x
    have prior : B j a≤cap j := Nat.le_of_not_gt (fun lt => safe ((guard_iff B active cap a).mpr ⟨j,activeJ,lt⟩))
    rw [selected_increment]
    exact Nat.add_le_add prior (ceiling j activeJ)
  · rw [other_unmoved B a x v j h]
    exact before j activeJ x

theorem capped_palette_bound {F : Family b} (S : State F)
    (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base : List (Fin b)) (nd : base.Nodup) (B : Bank r b)
    (active : List (Fin r)) (cap budget : Fin r→Nat)
    (cost : ∀ j∈active,total B j≤budget j)
    (T P C D : Nat) (guestCount : (S.occupied i).length≤T)
    (protectCount : (S.protectionBans i mode).length≤P)
    (previous : (S.predecessorNames i u).length≤C)
    (incidence : ∀ y∈S.predecessorNames i u,(S.usedNeighbors y).length≤D) :
    base.length≤(S.offered i u mode base (guard B active cap)).length+
      T+P+D*C+mass active (fun j => budget j/(cap j+1)) :=
  S.side_budget i u mode _ _ nd T _ P C D guestCount protectCount previous incidence
    (guard_count B active cap budget cost)

structure PaidStep {F : Family b} (S : State F) (i : Fin b) (u : Fin (F i).order) (a : Fin b)
    (B : Bank r b) (v : Fin r→Nat) where
  recorded : S.StepRecord i u a
  bank : Bank r b
  bankExact : bank=updated B a v

noncomputable def accept {F : Family b} (S : State F) (i : Fin b) (u : Fin (F i).order)
    (mode : Mode b) (base : List (Fin b)) (B : Bank r b) (a : Fin b) (v : Fin r→Nat)
    (active : List (Fin r)) (cap : Fin r→Nat) (fresh : u∉S.live i)
    (pick : a∈S.offered i u mode base (guard B active cap)) :
    PaidStep S i u a B v :=
  ⟨S.make_step i u mode base (guard B active cap) a fresh pick,updated B a v,rfl⟩

end BHPT.SmallCore.BlockEligibility.LoadCaps
