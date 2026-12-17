module
public import BHPT.PathChestRimToll

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

/-- One integral cover-down step. The residual on I differs from
the original induced graph only at *this* step's bounded-degree
inner payments. Removing them leaves the deeper protected square
on Z untouched. No inherited count is re-randomized. -/
structure Descent (v : Data b) (Z : List (Fin b)) (D : List (Trio b))
    (budget : Rat) (X : ArcStock b) : Prop where
  valid : Valid X
  distinct : X.Nodup
  balance : Balanced X
  core : onCore (sites v.I) X
  descent : ∃ R, (R++X).Perm (rim v.I v.E) ∧
    (∀ x ∈ sites v.I, mass (incident R x) ≤ budget) ∧
    (∀ e ∈ R, ¬outer Z e)
  rest : ∃ B, Tiled B ∧ (B++X).Perm (residual v.E D)
  full : ∃ P, Tiled P ∧ (bill D++P++X).Perm v.E

def tollRate (v : Data b) (ε g : Rat) := 2*(v.ρ*mass v.O+(ε+mass v.O*g))

theorem settle_network (q : Cleared v D ε Y) (s : Split v) (a : Sweep v Z ε g D)
    (rate : 0 ≤ v.ρ) (simple : v.E.Nodup) (valid : Valid v.E)
    (core : onCore (sites (domain v)) v.E) (p : Spend v Z Y [] (hooks Y (sites v.O)) R) :
    ∃ X, Descent v Z D (tollRate v ε g) X := by
  have sub : R ⊆ rim v.I v.E := by
    intro e he
    have z := p.charges e he
    exact rim_iff.mpr ⟨(residual_iff.mp (q.sub z.2.1)).1,z.2.2.1,z.2.2.2.1⟩
  let X := Binary.complement (rim v.I v.E) R
  have ok : (R++X).Perm (rim v.I v.E) :=
    Binary.complement_partition (simple.filter _) p.simple sub
  have xs : X ⊆ rim v.I v.E := fun _ h => (List.mem_filter.mp h).1
  have h : (hooks Y (sites v.O) ++ R ++ X).Perm Y := by
    rw [List.append_assoc]
    exact (ok.append_left _).trans (split_stock q s core simple)
  obtain ⟨B,tB,e⟩ := q.payment
  let P := B ++ (hooks Y (sites v.O) ++ R)
  have rr : (P++X).Perm (residual v.E D) := by
    rw [show P=B++(hooks Y (sites v.O)++R) from rfl,List.append_assoc]
    exact (h.append_left B).trans e
  have tile : Tiled P := tB.add p.tiled
  refine ⟨X,fun _ m => valid _ (rim_iff.mp (xs m)).1,(simple.filter _).filter _,
    Balanced.remaining (q.balanced.perm h.symm) p.tiled.balanced,?_,
    ⟨R,ok,fun _ hx => two_tolls q s a rate hx p.price,
      fun _ he => (p.charges _ he).2.2.2.2⟩,⟨P,tile,rr⟩,⟨P,tile,?_⟩⟩
  · intro f hf
    have h := (rim_iff.mp (xs hf)).2
    exact ⟨at_site.mpr h.1,at_site.mpr h.2⟩
  · rw [List.append_assoc]
    exact (rr.append_left _).trans a.exact

theorem cover_down (w : Supply v Z ε g d k) (s : Split v) (a : Sweep v Z ε g D)
    (fee : 0 ≤ ε) (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g)
    (reg : Regular v.E (domain v) v.I v.p d)
    (simple : v.E.Nodup) (valid : Valid v.E) (core : onCore (sites (domain v)) v.E)
    (room : ε+ε+(ε+mass v.I*(2*g)+v.ρ*v.ρ*(d*mass v.I)) <
      v.ρ*v.ρ*(v.p^2*mass v.I)) :
    ∃ X, Descent v Z D (tollRate v ε g) X := by
  obtain ⟨_,q⟩ := clear_outer s a fee rate reg room
  obtain ⟨_,p⟩ := network w q s a rate g0 reg core valid
  exact settle_network q s a rate simple valid core p

theorem Descent.finish {X : ArcStock b} {price : Rat} (d : Descent v Z D price X)
    (f : Tiled X) : Tiled v.E := by
  obtain ⟨P,t,h⟩ := d.full
  exact (((paid D).add t).add f).perm h

end BHPT.PathCase.Engine.Clear
