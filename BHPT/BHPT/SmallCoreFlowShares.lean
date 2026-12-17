module
public import BHPT.SmallCoreFlowCorrection

@[expose] public section

/-! Read signed pair adjustments from the actual ticket matching,
keeping the original regular-block and pair IDs unchanged. -/
namespace BHPT.SmallCore.ComplementaryFlow
open SafePairs.Native
variable {v u : Nat} {H : Graph v} {d : Fin v→Int}
local instance (e : Edge v) (i : Fin v) : Decidable (endpoint e i) := inferInstanceAs (Decidable (_∨_))

namespace Assignment
variable (Q : Assignment H (2*u) (correctedQuota H u d))

def countAt (e : Edge v) (i : Fin v) : Nat :=
  ((List.finRange (2*u)).filter (fun t => decide (Q.head (e,t)=i))).length

theorem countAt_not (e : Edge v) {i : Fin v} (off : ¬endpoint e i) : Q.countAt e i=0 := by
  unfold countAt
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t tm
  exact off ((of_decide_eq_true (List.mem_filter.mp tm).2) ▸ Q.head_incident (e,t))

theorem countAt_pair (e : Edge v) : Q.countAt e e.low+Q.countAt e e.high=2*u := by
  have split := Graph.length_filter_split (List.finRange (2*u)) (fun t => decide (Q.head (e,t)=e.low))
  rw [List.length_finRange] at split
  have eq : (List.finRange (2*u)).filter (fun t => !decide (Q.head (e,t)=e.low)) =
      (List.finRange (2*u)).filter (fun t => decide (Q.head (e,t)=e.high)) := by
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    rcases Q.head_incident (e,t) with a | b
    · simp [a,e.low_ne_high]
    · simp [b,e.low_ne_high.symm]
  rwa [eq] at split

def adjustment (e : Edge v) (i : Fin v) : Int :=
  (Q.countAt e i:Int) - (if endpoint e i then (u:Int) else 0)

theorem opposite (e : Edge v) : Q.adjustment e e.low+Q.adjustment e e.high=0 := by
  have pair := Q.countAt_pair e
  change ((Q.countAt e e.low:Int)-(if endpoint e e.low then (u:Int) else 0))+
    ((Q.countAt e e.high:Int)-(if endpoint e e.high then (u:Int) else 0))=0
  rw [ite_eq_left (.inl rfl),ite_eq_left (.inr rfl)]
  omega

theorem off_pair (e : Edge v) {i : Fin v} (off : ¬endpoint e i) : Q.adjustment e i=0 := by
  rw [adjustment,Q.countAt_not e off,ite_eq_right off]
  rfl

theorem adj_range (e : Edge v) (i : Fin v) : -(u:Int)≤Q.adjustment e i ∧ Q.adjustment e i≤(u:Int) := by
  by_cases on : endpoint e i
  · have c : Q.countAt e i≤2*u := by
      unfold countAt
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    rw [adjustment,ite_eq_left on]
    omega
  · rw [Q.off_pair e on]
    omega

private theorem read_tickets (E : List (Edge v)) (x : Fin v) :
    (bucket (tickets E (2*u)) Q.head x).length=mass E (fun e => Q.countAt e x) := by
  unfold bucket tickets countAt mass
  rw [List.filter_flatMap,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [List.filter_map,List.length_map]
  rfl

private theorem count_degree (x : Fin v) :
    mass H.edges (fun e => if endpoint e x then u else 0)=u*H.degree x := by
  have h := DegreeLedger.sum_filter_as_weight H.edges (Graph.incident x) (fun _ => u)
  change mass (H.edges.filter (Graph.incident x)) (fun _ => u)=
    mass H.edges (fun e => if Graph.incident x e then u else 0) at h
  rw [mass_const] at h
  change u*H.degree x=mass H.edges (fun e => if Graph.incident x e then u else 0) at h
  have fn : (fun e : Edge v => if Graph.incident x e then u else 0)=
      (fun e => if endpoint e x then u else 0) := by
    funext e
    by_cases lo : x=e.low <;> by_cases hi : x=e.high <;> simp [Graph.incident,endpoint,lo,hi]
  rw [fn] at h
  exact h.symm

private theorem cast_mass' (A : List α) (f : α→Nat) :
    (mass A f:Int)=signedMass A (fun x => (f x:Int)) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [mass,signedMass,Int.natCast_add] at *; omega

private theorem signed_sub (A : List α) (g h : α→Int) :
    signedMass A (fun x => g x-h x)=signedMass A g-signedMass A h := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (g a-h a)+signedMass A (fun x => g x-h x)=
      (g a+signedMass A g)-(h a+signedMass A h)
    rw [ih]
    omega

theorem row_delta (fit : ∀ x,0≤((u*H.degree x:Nat):Int)+d x) (x : Fin v) :
    signedMass H.edges (fun e => Q.adjustment e x)=d x := by
  simp only [adjustment]
  rw [signed_sub]
  have first : signedMass H.edges (fun e => (Q.countAt e x:Int))=(correctedQuota H u d x:Int) := by
    rw [←cast_mass',←Q.read_tickets,Q.heads_quota]
  have charge : signedMass H.edges (fun e => if endpoint e x then (u:Int) else 0)=
      ((u*H.degree x:Nat):Int) := by
    have eq : (fun e : Edge v => if endpoint e x then (u:Int) else 0)=
        (fun e => ((if endpoint e x then u else 0 : Nat):Int)) := by
      funext e
      by_cases h : endpoint e x <;> simp [h]
    rw [eq,←cast_mass',count_degree]
  rw [first,charge,quota_cast (fit x)]
  omega

end Assignment

/-- Actual integral adjustments, canceling opposite moves on each
individual pair while preserving all row correction equations. -/
theorem complementary_rows (H : Graph v) (u rate : Nat) (d : Fin v→Int)
    (v4 : 4≤v) (near : ∀ x,v≤H.degree x+3) (small : rate≤u*(v/2-2))
    (bound : ∀ i,-(rate:Int)≤d i ∧ d i≤(rate:Int))
    (total : signedMass (List.finRange v) d=0) :
    ∃ f : Edge v→Fin v→Int,
      (∀ e i,-(u:Int)≤f e i ∧ f e i≤(u:Int)) ∧
      (∀ e,f e e.low+f e e.high=0) ∧
      (∀ e i,¬endpoint e i→f e i=0) ∧
      ∀ i,signedMass H.edges (fun e => f e i)=d i := by
  obtain ⟨T⟩ := integral_correction H u rate d v4 near small bound total
  exact ⟨T.adjustment,T.adj_range,T.opposite,fun e _ => T.off_pair e,
    T.row_delta (correction_possible H u rate d v4 near small bound)⟩

end BHPT.SmallCore.ComplementaryFlow
