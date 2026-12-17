module
public import BHPT.PathChestTaking

@[expose] public section

/-! Recovery, with multiplicities, of the untouched inner graph
and the balanced graph left over for cover-down. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear Vacancy
variable {b : Nat} {v : Data b} {k l : Rat} {P : Pages b} {Q : Volume b}
  {IO OI : Sheets b}

def residual (E : ArcStock b) (L : List (Trio b)) := Binary.complement E (bill L)

theorem residual_iff {E : ArcStock b} {L : List (Trio b)} {e : Dart (Site b)} :
    e ∈ residual E L ↔ e ∈ E ∧ e ∉ bill L := by simp [residual,Binary.complement]

structure Partial (v : Data b) (L : List (Trio b)) : Prop where
  simple : (bill L).Nodup
  exact : (bill L ++ residual v.E L).Perm v.E
  intact : ∀ e ∈ v.E, e.1.2 ∈ v.I → e.2.2 ∈ v.I → e ∈ residual v.E L
  valid : Valid (residual v.E L)
  clean : (residual v.E L).Nodup
  balanced : Balanced (residual v.E L)

theorem leftover (s : Split v) (a : Fractional v k l IO OI P Q)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (S : State (sheet s a).net) :
    Partial v (Book.chosen (B:=sheet s a) S) := by
  let L := Book.chosen (B:=sheet s a) S
  have ok := Book.selected (B:=sheet s a) S
  have nd : (bill L).Nodup := Book.chosen_simple (B:=sheet s a) S
  have sub : bill L ⊆ v.E := bill_subset val (fun _ hd => (sheet_live s a (ok hd)).1)
  have e := Binary.complement_partition simple nd sub
  refine ⟨nd,e,?_,fun _ h => val _ (residual_iff.mp h).1,simple.filter _,
    Balanced.remaining (bal.perm e.symm) (paid L).balanced⟩
  intro g hg h₁ h₂
  refine residual_iff.mpr ⟨hg,?_⟩
  intro h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨d,hd,hr⟩ := List.mem_flatMap.mp hr
  have one := (sheet_live s a (ok hd)).2
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  cases c with
  | x => exact one (.inl ⟨h₁,h₂⟩)
  | y => exact one (.inr (.inl ⟨h₁,h₂⟩))
  | z => exact one (.inr (.inr ⟨h₁,h₂⟩))

theorem Partial.inside {M : List (Fin b)} {L : List (Trio b)}
    (h : onCore (sites M) v.E) : onCore (sites M) (residual v.E L) :=
  fun _ he => h _ (residual_iff.mp he).1

theorem Partial.finish {L : List (Trio b)} (p : Partial v L)
    (rest : Tiled (residual v.E L)) : Tiled v.E :=
  ((paid L).add rest).perm p.exact

end BHPT.PathCase.Engine.Round
