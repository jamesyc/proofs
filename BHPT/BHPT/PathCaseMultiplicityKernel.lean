module
public import BHPT.PathCaseMultiplicityRound
public import BHPT.PathCaseMultiplicityChain

@[expose] public section

/-! The finite transition lists are the genuine product-law tapes of
a nibble round. The child state retains the actual outcomes, so
future tests read the chosen labels without a second experiment. -/
namespace BHPT.PathCase
open BHPT.Coins BHPT.Nibble
variable {α : Type} [DecidableEq α]

def weightedTape (p : α→Rat) : List α→List ((α→Bool)×Rat)
  | [] => [(fun _=>false,1)]
  | a::L=>
    ((weightedTape p L).map fun b=>(put b.1 a false,(1-p a)*b.2))++
    ((weightedTape p L).map fun b=>(put b.1 a true,p a*b.2))

theorem weighted_tape_mean (p : α→Rat) (L : List α) (f : (α→Bool)→Rat) :
    ((weightedTape p L).map fun a=>a.2*f a.1).sum=expectation p L f := by
  induction L generalizing f with
  | nil => simp [weightedTape,expectation,Rat.add_zero]
  | cons a L ih =>
    rw [weightedTape,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def,Rat.mul_assoc]
    rw [rat_sum_map_scale,rat_sum_map_scale,ih (fun ω=>f (put ω a false)),ih (fun ω=>f (put ω a true))]
    rfl

theorem weighted_tape_nonnegative (p : α→Rat) (L : List α)
    (law : ∀ a∈L,0≤p a∧p a≤1) (x : (α→Bool)×Rat) (m : x∈weightedTape p L) :
    0≤x.2 := by
  induction L generalizing x with
  | nil =>
    simp only [weightedTape,List.mem_singleton] at m
    subst x
    exact (by decide : (0:Rat)≤1)
  | cons a L ih =>
    have h := law a (List.mem_cons_self ..)
    have good (b) (hb : b∈L) := law b (List.mem_cons_of_mem _ hb)
    rw [weightedTape,List.mem_append] at m
    rcases m with m|m
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp h.2) (ih good z hz)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact Rat.mul_nonneg h.1 (ih good z hz)

theorem weighted_tape_guard (p : α→Rat) (L : List α) (guard : (α→Bool)→Bool) :
    ((weightedTape p L).map fun a=>if guard a.1 then a.2 else 0).sum =
      expectation p L (fun ω=>indicator (guard ω)) := by
  rw [←weighted_tape_mean]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases guard a.1 <;> simp [indicator,Rat.mul_zero,Rat.mul_one]

variable {v m : Nat} {G : Hypergraph v m}

abbrev History (G : Hypergraph v m) := State G × List (Address v m→Bool)

def nextHistory (H : History G) (ω : Address v m→Bool) : History G :=
  (step H.1 (fun e=>ω (.inl e)) (fun x=>ω (.inr x)),ω::H.2)

def historyRead (S : History G) (T : History G) (W : List (List (Fin m))) : Bool :=
  match T.2 with
  | [] => false
  | ω::_=>W.all fun A=>A.any (fun e=>decide (e∈selected S.1 (fun e=>ω (.inl e))))

/-- The additional admissibility guard may reject any failures after
reading their outcomes. This only lowers the bound. No conditioning
on success is performed. -/
def boundedHistoryRound (p : History G→Address v m→Rat)
    (law : ∀ s a,0≤p s a∧p s a≤1)
    (W : List (List (Fin m))) (disj : W.Pairwise fun A B=>∀ a∈B,a∉A)
    (q : Rat) (q0 : 0≤q)
    (cap : ∀ s A,A∈W→(A.map (fun e=>p s (.inl e))).sum≤q)
    (admissible : History G→History G→Bool) : BoundedStep (History G) where
  trial s := (weightedTape (p s) (addresses v m)).map fun a=>(nextHistory s a.1,a.2)
  guard s T := historyRead s T W && admissible s T
  limit := q^W.length
  limit0 := Rat.pow_nonneg q0
  nonnegative s a ha := by
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp ha
    exact weighted_tape_nonnegative (p s) (addresses v m) (fun a _=>law s a) x u
  chance s := by
    rw [List.map_map]
    change ((weightedTape (p s) (addresses v m)).map (fun a=>if
      historyRead s (nextHistory s a.1) W && admissible s (nextHistory s a.1) then a.2 else 0)).sum ≤ _
    rw [weighted_tape_guard (p s) (addresses v m) (fun ω=>historyRead s (nextHistory s ω) W && admissible s (nextHistory s ω))]
    apply Rat.le_trans _ (round_joint_acceptance s.1 (p s) (law s) W disj q q0 (cap s))
    apply exp_mono (p s) (addresses v m) (fun a _=>law s a)
    intro ω
    change indicator ((W.all fun A=>A.any (fun e=>decide (e∈selected s.1 (fun e=>ω (.inl e))))) &&
      admissible s (nextHistory s ω)) ≤
      indicator (W.all fun A=>A.any (fun e=>decide (e∈selected s.1 (fun e=>ω (.inl e)))))
    cases W.all (fun A=>A.any (fun e=>decide (e∈selected s.1 (fun e=>ω (.inl e))))) <;>
      cases admissible s (nextHistory s ω) <;> decide

structure ScheduledProposal (G : Hypergraph v m) (q : Rat) where
  law : History G→Address v m→Rat
  legal : ∀ h a,0≤law h a∧law h a≤1
  covers : List (List (Fin m))
  disjoint : covers.Pairwise fun A B=>∀ a∈B,a∉A
  cap : ∀ h A,A∈covers→(A.map (fun e=>law h (.inl e))).sum≤q
  good : History G→History G→Bool

namespace ScheduledProposal
variable {q : Rat}

def kernel (q0 : 0≤q) (A : ScheduledProposal G q) : BoundedStep (History G) :=
  boundedHistoryRound A.law A.legal A.covers A.disjoint q q0 A.cap A.good

theorem scheduled_joint_acceptance (q0 : 0≤q) (A : List (ScheduledProposal G q)) (h : History G) :
    survivingMass (A.map (kernel q0)) h≤q^(A.map fun a=>a.covers.length).sum := by
  have z := surviving_mass_capped (A.map (kernel q0)) h
  rw [List.map_map] at z
  apply Rat.le_trans z
  change ((A.map (fun a=>q^a.covers.length)).prod)≤q^(A.map fun a=>a.covers.length).sum
  have e : ((A.map (fun a=>q^a.covers.length)).prod)=q^(A.map fun a=>a.covers.length).sum := by
    clear z
    have powadd (a b : Nat) : q^(a+b)=q^a*q^b := by
      induction b with
      | zero => simp [Rat.pow_zero,Rat.mul_one]
      | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]
    induction A with
    | nil => simp [Rat.pow_zero]
    | cons a A ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,powadd]
  rw [e]
  exact Rat.le_refl

end ScheduledProposal
end BHPT.PathCase
