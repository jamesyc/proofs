module
public import BHPT.AtomBulkFinishWatch

@[expose] public section

/-! Interpret observations on the true unpadded physical and guest resources.
A post-backup marked slot is a fact about an original local free vertex,
not a sum of relaxed vertex demands. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j → AtomTemplate v g}

private theorem eq_of_unique_name {α β : Type} {f : α → β} {L : List α}
    (nd : (L.map f).Nodup) {x y : α} (hx : x∈L) (hy : y∈L) (eq : f x = f y) :
    x=y := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    have h := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|hx'
    · rcases List.mem_cons.mp hy with rfl|hy
      · rfl
      · exact False.elim (h.1 (List.mem_map.mpr ⟨y,hy,eq.symm⟩))
    · rcases List.mem_cons.mp hy with rfl|hy
      · exact False.elim (h.1 (List.mem_map.mpr ⟨x,hx',eq⟩))
      · exact ih h.2 hx' hy

theorem PaidOrdinaryAtoms.pick_eq (P : PaidOrdinaryAtoms S) (a : Fin j)
    (t : AtomRealization (S a)) (mem : (⟨a,t⟩ : AtomChoice S) ∈ P.choices) :
    t=P.pick a := by
  have nd : (P.choices.map Sigma.fst).Nodup := P.allJobs.nodup_iff.mpr (List.nodup_finRange _)
  have h := eq_of_unique_name nd mem (P.pick_mem a) rfl
  exact eq_of_heq (Sigma.mk.inj h).2

abbrev BulkMark (S : Fin j → AtomTemplate v g) := (a : Fin j) → Fin (S a).free → Bool

def tupleMark (mark : BulkMark S) (i : Fin g) (y : Fin v) (a : AtomChoice S) : Prop :=
  (S a.1).guest=i ∧ ∃ t : Fin (S a.1).free, mark a.1 t = true ∧ a.2.atFree t = y

open scoped Classical in
noncomputable def markedSlot (mark : BulkMark S) (i : Fin g) (y : Fin v) (a : AtomChoice S) : Rat :=
  if tupleMark mark i y a then 1 else 0

def paidMark (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (i : Fin g) (y : Fin v) : Prop :=
  ∃ (a : Fin j) (t : Fin (S a).free),
    (S a).guest=i ∧ mark a t=true ∧ (P.pick a).atFree t=y

theorem tupleMark_slot {mark : BulkMark S} {i : Fin g} {y : Fin v} {a : AtomChoice S}
    (h : tupleMark mark i y a) : (i,y)∈a.slots := by
  obtain ⟨eq,t,_,hy⟩ := h
  have slot : y∈a.2.slots := List.mem_map.mpr ⟨t,List.mem_finRange _,hy⟩
  exact List.mem_map.mpr ⟨y,slot,Prod.ext eq rfl⟩

theorem paidMark_iff (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (i : Fin g) (y : Fin v) :
    paidMark P mark i y ↔ ∃ a∈P.choices,tupleMark mark i y a := by
  constructor
  · rintro ⟨a,t,h,h₁,h₂⟩
    exact ⟨_,P.pick_mem a,h,t,h₁,h₂⟩
  · rintro ⟨⟨a,R⟩,m,h,t,h₁,h₂⟩
    exact ⟨a,t,h,h₁,by rw [←P.pick_eq a R m]; exact h₂⟩

open scoped Classical in
theorem single_indicator_sum {α : Type} (L : List α) (p : α → Prop) [DecidablePred p]
    (uniq : L.Pairwise (fun x y => p x → p y → False)) :
    (L.map (fun x => if p x then (1:Rat) else 0)).sum = if ∃ x∈L,p x then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h := List.pairwise_cons.mp uniq
    rw [List.map_cons,List.sum_cons,ih h.2]
    by_cases hit : p a
    · have none : ¬∃ x∈L,p x := by
        rintro ⟨x,hx,px⟩
        exact h.1 x hx hit px
      rw [ite_eq_left hit,ite_eq_right none,ite_eq_left (show ∃x∈a::L,p x from
        ⟨a,List.mem_cons_self ..,hit⟩),Rat.add_zero]
    · simp [hit,Rat.zero_add]

open scoped Classical in
theorem paid_marked_slot (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (i : Fin g) (y : Fin v) :
    (P.choices.map (markedSlot mark i y)).sum = if paidMark P mark i y then 1 else 0 := by
  simp only [paidMark_iff]
  apply single_indicator_sum _ (tupleMark mark i y)
  exact (List.pairwise_flatMap.mp P.slotsDistinct).2.imp
    (fun d a b => d _ (tupleMark_slot a) _ (tupleMark_slot b) rfl)

def paidPhysical (P : PaidOrdinaryAtoms S) (e : Edge v) : Nat :=
  if e ∈ P.choices.flatMap AtomChoice.edges then 1 else 0

theorem paid_physical_indicator (P : PaidOrdinaryAtoms S) (e : Edge v) :
    (P.choices.map (fun t => if e∈t.edges then (1:Rat) else 0)).sum = (paidPhysical P e:Rat) := by
  classical
  have unique := (List.pairwise_flatMap.mp P.edgesDistinct).2
  have h := single_indicator_sum P.choices (fun a => e∈a.edges)
    (unique.imp (fun d a b => d e a e b rfl))
  by_cases hit : e∈P.choices.flatMap AtomChoice.edges
  · rw [ite_eq_left (List.mem_flatMap.mp hit)] at h
    simpa only [paidPhysical,ite_eq_left hit,Rat.natCast_ofNat] using h
  · rw [ite_eq_right (fun u => hit (List.mem_flatMap.mpr u))] at h
    simpa only [paidPhysical,ite_eq_right hit,Rat.natCast_ofNat] using h

end BHPT.AtomPrep
