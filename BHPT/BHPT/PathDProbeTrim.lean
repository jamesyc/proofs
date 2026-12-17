module
public import BHPT.PathDProbePrice

@[expose] public section

/-! Transfer the Bernoulli observation through the actual cap-respecting
trim, using row edit bounds horizontally and column bounds vertically. -/
namespace BHPT.PathCase.DPair
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments Engine

variable {j b s t : Nat}

namespace Probe
variable (Q : Probe s t) (H : Grid j b s t) (E : Fin j → List (Fin b))

theorem shift {r k : Nat} {U W : Address j b→Bool}
    (h : Q.Good k) (edit : ∀ x, edits (List.finRange s)
      (fun i => U (H.addr i x)) (fun i => W (H.addr i x)) ≤ r) :
    Near (Q.count H W:Rat) (Q.count H U:Rat) ((k*r:Nat):Rat) := by
  let L := List.finRange s
  let a (ω : Address j b→Bool) (p : Fin t × Bool) (i) := ω (H.addr i p.1) == p.2
  let T := (Q.gate,Q.gate)::Q.flags.map (fun p => (a U p,a W p))
  have e1 : condition (T.map Prod.fst) = Q.read H U := by
    funext i
    simp only [T,condition,List.map_cons,List.all_cons,List.all_map,Function.comp_def,a,read]
  have e2 : condition (T.map Prod.snd) = Q.read H W := by
    funext i
    simp only [T,condition,List.map_cons,List.all_cons,List.all_map,Function.comp_def,a,read]
  have no : edits L Q.gate Q.gate=0 := by simp [edits]
  have each (F : List (Fin t × Bool)) :
      (F.map fun p => edits L (a U p) (a W p)).sum ≤ F.length*r := by
    induction F with
    | nil => simp
    | cons p F ih =>
      have lt : edits L (a U p) (a W p) ≤ r := by
        unfold a
        rw [label_prescription_edit]
        exact edit p.1
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have limit : (T.map fun p => edits L p.1 p.2).sum≤k*r := by
    simp only [T,List.map_cons,List.sum_cons,no,Nat.zero_add,List.map_map,Function.comp_def]
    exact Nat.le_trans (each _) (Nat.mul_le_mul_right r h.1)
  have pair := pattern_change L T
  dsimp only at pair
  rw [e1,e2] at pair
  have bound {x y z : Nat} (u : x≤y+z) (v : z≤k*r) : (x:Rat)≤(y:Rat)+((k*r:Nat):Rat) := by
    rw [←Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr (by omega)
  exact ⟨bound pair.2 limit,bound pair.1 limit⟩

def Accurate (N : Nat) (m : Fin j→Rat) (u : Rat) (ω : Address j b→Bool) : Prop :=
  -u<score (Q.cells H E N) ω-forecast (rowLaw E m) (Q.cells H E N) ∧
  score (Q.cells H E N) ω-forecast (rowLaw E m) (Q.cells H E N)<u

theorem measured {N : Nat} {m : Fin j→Rat} {u : Rat} {ω : Address j b→Bool}
    (N0 : 0<(N:Rat)) (ok : Q.Accurate H E N m u ω) :
    Near (Q.count H (chosen (sample E ω)):Rat) (Q.mean H E m) ((N:Rat)*u) := by
  rw [Accurate,raw,expected] at ok
  have h : Near ((N:Rat)⁻¹*(Q.count H (chosen (sample E ω)):Rat))
      ((N:Rat)⁻¹*Q.mean H E m) u := ⟨by grind only,by grind only⟩
  have k := h.scale (Rat.le_of_lt N0)
  rwa [←Rat.mul_assoc,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt N0),
    Rat.one_mul,Rat.one_mul] at k

theorem estimate {N k r : Nat} {m : Fin j→Rat} {u : Rat} {ω : Address j b→Bool}
    (N0 : 0<(N:Rat)) (ok : Q.Accurate H E N m u ω) (h : Q.Good k)
    (V : Address j b→Bool) (edit : ∀ x, edits (List.finRange s)
      (fun i => chosen (sample E ω) (H.addr i x)) (fun i => V (H.addr i x)) ≤ r) :
    Near (Q.count H V:Rat) (Q.mean H E m) (((k*r:Nat):Rat)+(N:Rat)*u) :=
  (Q.shift H h edit).combine (Q.measured H E N0 ok)

end Probe
end BHPT.PathCase.DPair
