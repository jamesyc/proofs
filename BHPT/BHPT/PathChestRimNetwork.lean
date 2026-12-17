module
public import BHPT.PathChestRimIncidence

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

theorem pay_spokes (q : Cleared v D ε Y) (s : Split v) (valid : Valid v.E)
    (core : onCore (sites (domain v)) v.E) (hx : x ∈ sites v.O) {J : Stock (Fin b)}
    (p : Weave (offer v Z R x) (wing Y v.I x true) (wing Y v.I x false) J) :
    Spend v Z Y R (hinge Y x) (J.map (middle x)) := by
  have perm := pulses_hinge q s core hx p
  have nd : (J.map Prod.fst).Nodup :=
    p.left.symm.nodup ((List.nodup_append.mp s.simple).1.filter _)
  refine ⟨nodup_key (nodup_of_key nd) (fun _ _ _ _ h => congrArg label h),?_,
    (pulses_cost x J).perm perm, (pulses_pay x J).perm (perm.append_right _)⟩
  intro e he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
  have start : across v.E x y.1 y.2 ∧ legal Z R x y.1 y.2 :=
    Bool.and_eq_true_iff.mp (p.valid y hy)
  have l : y.1 ∈ v.I := wing_point (wing_hit p hy true)
  have r : y.2 ∈ v.I := wing_point (wing_hit p hy false)
  have arc : middle x y ∈ v.E := (across_arc valid).mp start.1
  have keep : ¬ (y.1 ∈ Z ∧ y.2 ∈ Z) ∧ middle x y ∉ R := by
    have h := start.2
    simpa only [legal,protectedCut,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_false_iff_not,decide_eq_true_eq] using h
  exact ⟨keep.2,q.inner _ arc l r,l,r,keep.1⟩

def hooks (Y : ArcStock b) (U : List (Site b)) := U.flatMap (hinge Y)

theorem pay_from (w : Supply v Z ε g d k) (q : Cleared v D ε Y) (s : Split v)
    (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g)
    (reg : Regular v.E (domain v) v.I v.p d) (core : onCore (sites (domain v)) v.E)
    (valid : Valid v.E) {todo : List (Site b)} (mem : todo ⊆ sites v.O)
    (h : calm v Y k todo R) :
    ∃ B, Spend v Z Y R (hooks Y todo) B := by
  induction todo generalizing R with
  | nil => exact ⟨[],Spend.blank ..⟩
  | cons x todo ih =>
    have hx := mem (List.mem_cons_self ..)
    obtain ⟨J,p,go⟩ := execute w q s a rate g0 reg core hx h
    obtain ⟨B,hB⟩ := ih (fun _ g => mem (List.mem_cons_of_mem _ g)) go
    exact ⟨_,(pay_spokes q s valid core hx p).next hB⟩

theorem network (w : Supply v Z ε g d k) (q : Cleared v D ε Y) (s : Split v)
    (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g)
    (reg : Regular v.E (domain v) v.I v.p d) (core : onCore (sites (domain v)) v.E)
    (valid : Valid v.E) : ∃ B, Spend v Z Y [] (hooks Y (sites v.O)) B :=
  pay_from w q s a rate g0 reg core valid (List.Subset.refl _) (begin_calm w q s a rate)

end BHPT.PathCase.Engine.Clear
