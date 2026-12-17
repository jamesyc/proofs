module
public import BHPT.PathChestRelativeSweep

@[expose] public section

namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b : Nat} {v : Data b} {Z : List (Fin b)} {ε g d : Rat}
  {D : List (Trio b)} {u w : Site b} {c : Role}

theorem RelativeSweep.corners (a : RelativeSweep v Z ε g D) (rate : 0 ≤ v.ρ)
    (reg : Regular v.E (domain v) v.I v.p d)
    (hu : u ∈ sites v.O) (hw : w ∈ sites v.O)
    (h : c ≠ u.1) (h' : c ≠ w.1) (ne : u.2 ≠ w.2) :
    Near (neighbours (residual v.E D) c v.I [u,w]) (v.ρ*v.ρ*(v.p^2*mass v.I))
      (ε+mass v.I*(3*v.ρ*g)+v.ρ*v.ρ*(d*mass v.I)) := by
  have p : Admissible c [u,w] := by simp [Admissible,h,h',ne]
  have sub : sites v.O ⊆ sites (domain v) := sub_sites (List.subset_append_right ..)
  have q := reg c [u,w] p (by simp [sub hu,sub hw])
  have k := a.two c u hu w hw h h' (fun e => ne (congrArg Prod.snd e))
  exact (near_small k).combine (q.scale (p:=v.ρ*v.ρ) (Rat.mul_nonneg rate rate))

end BHPT.PathCase.Engine.Round

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

def ample (v : Data b) (ε g d : Rat) : Prop :=
  ε+ε+(ε+mass v.I*(3*v.ρ*g)+v.ρ*v.ρ*(d*mass v.I)) < v.ρ*v.ρ*(v.p^2*mass v.I)

theorem enough_tips (a : RelativeSweep v Z ε g D) (rate : 0 ≤ v.ρ)
    (reg : Regular v.E (domain v) v.I v.p d) (room : ample v ε g d) :
    rich (residual v.E D) v.I v.O ε := by
  intro e he
  obtain ⟨h,x,y⟩ := rim_iff.mp he
  have o := a.valid _ h
  have h' := (a.corners rate reg (u:=e.1) (w:=e.2) (at_site.mpr x) (at_site.mpr y)
    (c:=e.1.1.prev) e.1.1.no_reverse (by rw [← o.1];exact e.1.1.next.neq) o.2).down
  unfold ample at room
  grind only

/-- Closed relative-price layer theorem, including all the optional
guest measurements on the initial layer. -/
theorem relative_cover {t R₀ : Nat} {IO OI : Sheets b} {U : Pages b} {W : Volume b}
    {η : Rat} (s : Split v) (a : Damped v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (rate : 0 ≤ v.ρ ∧ 2*v.ρ ≤ 1) (z : Z.Nodup)
    (big : precision k R₀ ≤ t) (pos : 0 < η)
    (size : sweepCut k η ≤ (domain v).length)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (domain v) q)
    (extra : menus.length ≤ (domain v).length^9)
    (g0 : 0 ≤ v.ρ*levelGap k t) (reg : Regular v.E (domain v) v.I v.p d)
    (core : onCore (sites (domain v)) v.E)
    (w : Supply v Z (η*mass (domain v)) (v.ρ*levelGap k t) d k)
    (room : ample v (η*mass (domain v)) (v.ρ*levelGap k t) d) :
    ∃ D X, Descent v Z D (tollRate v (η*mass (domain v)) (v.ρ*levelGap k t)) X ∧
      ∀ q ∈ menus, Small (η*mass (domain v))
        (recorded D q - predicted (Round.sheet s a.density) q) := by
  have small := rate.2
  obtain ⟨D,h,l⟩ := relative_sweep s a val simple bal ⟨rate.1,by grind⟩ z w.next
    big pos size menus safe extra
  obtain ⟨X,q⟩ := cover_rich w s (h.drop small g0) (Rat.mul_nonneg (Rat.le_of_lt pos) (mass0 _))
    rate.1 g0 reg simple val core (enough_tips h rate.1 reg room)
  exact ⟨D,X,q,l⟩

end BHPT.PathCase.Engine.Clear
