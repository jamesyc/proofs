module
public import BHPT.SmallCoreTerminalReserveSplit
public import BHPT.SmallCoreDamagedSecond

@[expose] public section

/-! The native reserve trace and final first/second row interfaces have
the same literal pending copy type. -/
namespace BHPT.SmallCore.BipartiteCopies.Reserve
open Prescribed

variable {b p k l : Nat} {G : BipartiteCopies b b p} (R : G.Reserve k)

private theorem flatten_map (A : List (List α)) (f : α→β) :
    (A.map (fun S => S.map f)).flatten=A.flatten.map f := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

private theorem map_finRange (A : List α) : (List.finRange A.length).map A.get=A := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem first_reindex (d : Nat) (L : List (Fin l×List (Fin (R.first d).length)))
    (exactCopies : (L.map Prod.snd).flatten.Perm (List.finRange (R.first d).length)) :
    ((L.map (fun a => a.2.map (R.first d).get)).flatten).Perm (R.first d) := by
  have h := exactCopies.map (R.first d).get
  rw [map_finRange] at h
  change (L.map (fun a => a.2.map (R.first d).get)).flatten.Perm _
  rw [show (L.map (fun a => a.2.map (R.first d).get))=
      (L.map Prod.snd).map (fun S => S.map (R.first d).get) by simp [List.map_map,Function.comp_def]]
  rw [flatten_map]
  exact h

/-- Color, cut, and reindex the first-demand inventory into precisely
the original partner bills. The graph input is the first side of the
actual reserve split, not an anonymous graph postulated separately. -/
theorem author_first (d colors floor : Nat) (partners : List (Fin l)) (bill : Fin l→Nat)
    (total : mass partners bill=(R.first d).length)
    (left : ∀ x,(G.restrict (R.first d)).leftDegree x≤colors)
    (right : ∀ y,(G.restrict (R.first d)).rightDegree y≤colors)
    (nearly : colors*floor+colors≤(R.first d).length) :
    ∃ L : List (Fin l×List (Fin (R.first d).length)),
      L.map Prod.fst=partners ∧
      ((L.map (fun a => a.2.map (R.first d).get)).flatten).Perm (R.first d) ∧
      ∀ S∈L,S.2.length=bill S.1 ∧
        (∀ x,((G.restrict (R.first d)).restrict S.2).leftDegree x*floor≤bill S.1+2*floor) ∧
        ∀ y,((G.restrict (R.first d)).restrict S.2).rightDegree y*floor≤bill S.1+2*floor := by
  obtain ⟨C,balanced⟩ := (G.restrict (R.first d)).equitable_copies left right
  obtain ⟨ids,exactCopies⟩ := C.firstLedger_exact partners bill total
  exact ⟨C.firstLedger partners bill,ids,R.first_reindex d _ exactCopies,
    fun S Sm => C.firstLedger_degrees partners bill total floor
      (C.floor_from_equitable floor balanced nearly) Sm⟩

/-- Directly invoke the second-side joint Galvin step on the actual
perfect matching copies retained from this block's untouched reserve. -/
theorem author_second (partners : List (Fin l)) (distinct : partners.Nodup)
    (neighbor : Fin l→Fin b→List (Fin b)) (s : Fin l→Nat)
    (room : mass partners s≤k)
    (nd : ∀ j∈partners,∀ x,(neighbor j x).Nodup)
    (size : ∀ j∈partners,∀ x,(neighbor j x).length=s j) :
    let selected := R.second (mass partners s)
    ∃ c : Fin selected.length→Fin l×Fin b,
      (∀ e,(c e).1∈partners ∧ (c e).2∈neighbor (c e).1 (G.right (selected.get e))) ∧
      (∀ e f,G.left (selected.get e)=G.left (selected.get f)→c e=c f→e=f) ∧
      (∀ e f,G.right (selected.get e)=G.right (selected.get f)→c e=c f→e=f) ∧
      ∀ x j y,j∈partners→y∈neighbor j x→∃ e,G.right (selected.get e)=x ∧ c e=(j,y) := by
  let d := mass partners s
  have deg := R.second_regular d room
  exact finish_second (G.restrict (R.second d)) partners distinct neighbor s nd size
    (fun a => Nat.le_of_eq (deg.1 a)) deg.2

end BHPT.SmallCore.BipartiteCopies.Reserve
