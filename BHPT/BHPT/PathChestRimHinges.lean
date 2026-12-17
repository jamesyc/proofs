module
public import BHPT.PathChestRimNetwork

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

theorem hinge_mem {e : Rim b} :
    e ∈ hinge Y x ↔ e ∈ Y ∧ (e.1 = x ∨ e.2 = x) := by
  rw [hinge,List.mem_append,fan_mem,fan_mem]
  simp [source,and_or_left]

theorem hinge_simple (q : Cleared v D ε Y) (hx : x ∈ sites v.O) :
    (hinge Y x).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨q.clean.filter _,q.clean.filter _,?_⟩
  intro e he f hf eq
  subst f
  have l : e.1 = x := (fan_mem.mp he).2
  have r : e.2 = x := (fan_mem.mp hf).2
  exact q.annulus e (fan_mem.mp he).1
    ⟨by rw [l]; exact at_site.mp hx,by rw [r]; exact at_site.mp hx⟩

theorem hinge_unique (q : Cleared v D ε Y) (hx : x ∈ sites v.O)
    (hy : y ∈ sites v.O) {e : Rim b} (he : e ∈ hinge Y x) (hf : e ∈ hinge Y y) :
    x = y := by
  have h := hinge_mem.mp he
  have l := q.annulus e h.1
  rcases h.2 with rfl | rfl <;> rcases (hinge_mem.mp hf).2 with rfl | rfl
  · rfl
  · exact False.elim (l ⟨at_site.mp hx,at_site.mp hy⟩)
  · exact False.elim (l ⟨at_site.mp hy,at_site.mp hx⟩)
  · rfl

theorem hooks_simple (q : Cleared v D ε Y) {S : List (Site b)}
    (n : S.Nodup) (s : S ⊆ sites v.O) : (hooks Y S).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons a S ih =>
    have p := List.nodup_cons.mp n
    have ha := s (List.mem_cons_self ..)
    have rest : S ⊆ sites v.O := fun _ h => s (List.mem_cons_of_mem _ h)
    unfold hooks
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hinge_simple q ha,ih p.2 rest,?_⟩
    intro e he f hf eq
    subst f
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hf
    have e := hinge_unique q ha (rest hx) he h
    exact p.1 (e.symm ▸ hx)

theorem hooks_mem {e : Rim b} :
    e ∈ hooks Y (sites L) ↔ e ∈ Y ∧ (e.1.2 ∈ L ∨ e.2.2 ∈ L) := by
  constructor
  · intro h
    obtain ⟨a,ha,p⟩ := List.mem_flatMap.mp h
    have g := hinge_mem.mp p
    exact ⟨g.1,g.2.imp (fun q => by rw [q];exact at_site.mp ha)
      (fun q => by rw [q];exact at_site.mp ha)⟩
  · rintro ⟨h,p|p⟩
    · exact List.mem_flatMap.mpr ⟨e.1,at_site.mpr p,hinge_mem.mpr ⟨h,.inl rfl⟩⟩
    · exact List.mem_flatMap.mpr ⟨e.2,at_site.mpr p,hinge_mem.mpr ⟨h,.inr rfl⟩⟩

theorem split_stock (q : Cleared v D ε Y) (s : Split v)
    (core : onCore (sites (domain v)) v.E) (simple : v.E.Nodup) :
    (hooks Y (sites v.O) ++ rim v.I v.E).Perm Y := by
  have distinct := hooks_simple q (site_nd (List.nodup_append.mp s.simple).2.1)
    (List.Subset.refl _)
  have nd : (hooks Y (sites v.O) ++ rim v.I v.E).Nodup := by
    rw [List.nodup_append]
    refine ⟨distinct,simple.filter _,?_⟩
    intro e he f hf eq
    subst f
    have z := (rim_iff.mp hf).2
    exact ((hooks_mem.mp he).2).elim (fun h => s.not_inner h z.1)
      (fun h => s.not_inner h z.2)
  apply (List.perm_ext_iff_of_nodup nd q.clean).mpr
  intro e
  rw [List.mem_append,hooks_mem,rim_iff]
  constructor
  · rintro (⟨h,_⟩ | ⟨h,l,r⟩)
    · exact h
    · exact q.inner _ h l r
  · intro h
    have old := (residual_iff.mp (q.sub h)).1
    have a := core e old
    have l := List.mem_append.mp (at_site.mp a.1 : e.1.2 ∈ v.I++v.O)
    have r := List.mem_append.mp (at_site.mp a.2 : e.2.2 ∈ v.I++v.O)
    rcases l with l|l
    · rcases r with r|r
      · exact .inr ⟨old,l,r⟩
      · exact .inl ⟨h,.inr r⟩
    · exact .inl ⟨h,.inl l⟩

end BHPT.PathCase.Engine.Clear
