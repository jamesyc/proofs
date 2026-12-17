module
public import BHPT.PathChestTouches

@[expose] public section

/-! Cyclic correction with a common roster of subsequent tests.
Only the crude undirected two-path supply and original row gaps
are hypotheses on the uncoloured graph. -/
namespace BHPT.PathCase
open Orientation
variable {b j : Nat} {C : Chest b j}

namespace SideProbe
def released (T : SideProbe b) (C : Chest b j) (A : Direction b) (e : Nat) :=
  Window (T.raw C) (2^T.poles.length*T.hits A) (2^T.poles.length*e)

end SideProbe

/-- Every test named in R must be protected; also include
the mandatory probes needed for the orientation switches. -/
structure Roster (R : List (SideProbe b)) : Prop where
  single : ∀ s x, SideProbe.single s x ∈ R
  path : ∀ s u w ne, SideProbe.path s u w ne ∈ R

/-- E is the trial rounding error per probe, H the old imbalance.
The surplus cap F and saturation budget S are purely numerical. -/
structure SwitchRoom (C : Chest b j) (E H F S : Nat) : Prop where
  gap : ∀ s x, Window ((C.side s).degree x) (2*C.demand s x) H
  saturated : (H+E)*b < F*(S+1)
  common : ∀ s u w ne,
    4*(2*(H+E)+4*F+S+E) < (SideProbe.path s u w ne).raw C

structure Trial (C : Chest b j) (R : List (SideProbe b)) (E : Nat) (A : Direction b) : Prop where
  actual : ∀ s, Orients (C.side s) (A s)
  concentration : ∀ T ∈ R, T.released C A E

variable {R : List (SideProbe b)} {E H F S : Nat} {A : Direction b}

theorem Trial.correct_one (p : Trial C R E A) (L : Roster R)
    (G : SwitchRoom C E H F S) (s : Bool) :
    Nonempty (Repair (A s) (C.demand s) (H+E) F) := by
  have err (x : Fin b) :
      out (A s) x - C.demand s x + (C.demand s x - out (A s) x) ≤ H+E := by
    have fair := p.concentration _ (L.single s x)
    unfold SideProbe.released at fair
    rw [SideProbe.single_raw,SideProbe.single_hits _ _ _ (p.actual s).nd] at fair
    change Window _ (2*out (A s) x) (2*E) at fair
    rcases fair with ⟨_,_⟩
    rcases G.gap s x with ⟨_,_⟩
    omega
  apply correct (S := S) _ _ _ _ (p.actual s).simple (p.actual s).loop_free
  · exact (C.demand_mass s).trans (p.actual s).length.symm
  · exact err
  · have h := DegreeLedger.sum_map_le (List.finRange b)
      (fun x => out (A s) x - C.demand s x) (fun _ => H+E)
      (fun x _ => Nat.le_trans (Nat.le_add_right _ _) (err x))
    rw [DegreeLedger.sum_map_const,List.length_finRange] at h
    rw [series_map]
    exact Nat.lt_of_le_of_lt h G.saturated
  · intro u w hu hw
    have ne : u ≠ w := by intro eq; subst w; omega
    have fair := (p.concentration _ (L.path s u w ne)).left
    rw [SideProbe.path_hits] at fair
    change _ ≤ 4*(candidates (A s) (u,w)).length + 4*E at fair
    have room := G.common s u w ne
    omega

theorem Trial.repair (p : Trial C R E A) (L : Roster R) (G : SwitchRoom C E H F S) :
    ∃ B, C.Frame B ∧ ∀ T ∈ R,
      T.released C B (E+T.poles.length*(H+E+2*F)) := by
  let D := fun s => Classical.choice (p.correct_one L G s)
  refine ⟨Switches.output D, ⟨?_,fun s => (D s).calibrated⟩, ?_⟩
  · intro s
    exact (D s).physical.trans (p.actual s)
  · intro T hT
    unfold SideProbe.released
    rw [Nat.mul_add]
    exact (p.concentration T hT).trans ((Switches.loss D T).scale _)

end BHPT.PathCase
