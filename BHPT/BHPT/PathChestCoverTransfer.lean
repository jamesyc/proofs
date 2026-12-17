module
public import BHPT.PathChestCoverDown

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

/-- The form used for recursive layers: common-neighbour richness
is proved by a *relative* two-edge estimate when a coarser regularity
window would give a vacuous lower bound on such a rare test. -/
theorem cover_rich (w : Supply v Z ε g d k) (s : Split v) (a : Sweep v Z ε g D)
    (fee : 0 ≤ ε) (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g)
    (reg : Regular v.E (domain v) v.I v.p d)
    (simple : v.E.Nodup) (valid : Valid v.E) (core : onCore (sites (domain v)) v.E)
    (room : rich (residual v.E D) v.I v.O ε) :
    ∃ X, Descent v Z D (tollRate v ε g) X := by
  obtain ⟨_,draw⟩ := greedy a.outer a.valid (List.nodup_append.mp s.simple).1 room a.clean
  have q := settle s a fee draw
  obtain ⟨_,p⟩ := network w q s a rate g0 reg core valid
  exact settle_network q s a rate simple valid core p

/-- Closed single-layer version, retaining any extra guest probes.
The target is the *same* first matching, before any adaptive changes. -/
theorem measured_cover {t R₀ : Nat} {IO OI : Sheets b} {U : Pages b} {W : Volume b}
    {η : Rat} (s : Split v) (a : Panel v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1) (z : Z.Nodup)
    (big : precision k R₀ ≤ t) (pos : 0 < η)
    (size : sweepCut k η ≤ (domain v).length)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (domain v) q)
    (extra : menus.length ≤ (domain v).length^9)
    (g0 : 0 ≤ levelGap k t) (reg : Regular v.E (domain v) v.I v.p d)
    (core : onCore (sites (domain v)) v.E)
    (w : Supply v Z (η*mass (domain v)) (levelGap k t) d k)
    (room : ∀ D, Sweep v Z (η*mass (domain v)) (levelGap k t) D →
      rich (residual v.E D) v.I v.O (η*mass (domain v))) :
    ∃ D X, Descent v Z D (tollRate v (η*mass (domain v)) (levelGap k t)) X ∧
      ∀ q ∈ menus, Small (η*mass (domain v))
        (recorded D q - predicted (Round.sheet s a.density) q) := by
  obtain ⟨D,h,l⟩ := sweep s a val simple bal rate z w.next big pos size menus safe extra
  obtain ⟨X,q⟩ := cover_rich w s h (Rat.mul_nonneg (Rat.le_of_lt pos) (mass0 _))
    rate.1 g0 reg simple val core (room D h)
  exact ⟨D,X,q,l⟩

theorem Descent.preserved {X : ArcStock b} (q : Descent v Z D d X)
    (sub : Z ⊆ v.I) {e : Rim b} (inZ : e ∈ rim Z v.E) : e ∈ X := by
  have p := rim_iff.mp inZ
  obtain ⟨B,t,_,never⟩ := q.descent
  have a : e ∈ rim v.I v.E := rim_iff.mpr ⟨p.1,sub p.2.1,sub p.2.2⟩
  exact (List.mem_append.mp (t.symm.subset a)).resolve_left (fun h => never e h p.2)

theorem Descent.sub {X : ArcStock b} (q : Descent v Z D d X) :
    X ⊆ rim v.I v.E := by
  obtain ⟨_,t,_,_⟩ := q.descent
  exact fun _ h => t.subset (List.mem_append_right _ h)

end BHPT.PathCase.Engine.Clear
