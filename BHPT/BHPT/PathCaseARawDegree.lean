module
public import BHPT.PathCaseADegreeLedger
public import BHPT.PathCaseBRelativeRead

@[expose] public section

namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.TerminalMoments
variable {v g c : Nat}

def RawStar.degree (x : Fin v) : RawStar v g := ⟨[x],[],by simp,by simp⟩

theorem RawStar.degree_count (x : Fin v) (G : Graph v) (s : Fin g→Fin v→Bool) :
    (RawStar.degree x).physicalCount G s=G.degree x := by
  rw [←host_neighbors_degree,RawStar.physicalCount,List.countP_eq_length_filter]
  have p : condition ((RawStar.degree x).tests G s) = (fun y => AdjBit G x y) := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [RawStar.condition_true,adjBit_true]
    simp [RawStar.degree]
  rw [p]
  unfold hostNeighbors
  congr 1

namespace RawThin.P3Outer
variable {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

theorem measured_raw_degree (h : P3Outer L excluded Q P X δ p ρ s k)
    (x : Fin v) (v0 : 0<v) (p0 : 0≤p ∧ p≤1) (s0 : ∀ i,0≤s i ∧ s i≤1)
    (q : RawQuery.neighbors (RawStar.degree x)∈Q) :
    Box (((rawGraph (raw h.tape)).degree x:Rat) - p*(v:Rat)) (δ*(v:Rat)+1) := by
  let Y : RawStar v g := .degree x
  have b := raw_query (.neighbors Y) q h
  change Box (((Y.hits (raw h.tape)).length:Rat)*(v:Rat)⁻¹-Y.forecast p s) δ at b
  rw [RawStar.actual_count,RawStar.degree_count] at b
  have bb := Y.tilt_to_nominal p p s s 0 v0 p0 p0
    s0 s0 (by simp [Box,Rat.sub_self])
    (fun _ => by simp [Box,Rat.sub_self])
  have bn : Box (Y.forecast p s-p) (v:Rat)⁻¹ := by
    simp only [Y,RawStar.degree,List.length_cons,List.length_nil,Nat.zero_add,List.map_nil,List.prod_nil,
      Rat.pow_one,Rat.mul_one,Nat.add_zero,Rat.natCast_ofNat,Rat.mul_zero,Rat.zero_add,Rat.one_mul] at bb
    exact bb
  have vn := Rat.natCast_pos.mpr v0
  have vbox : Box (v:Rat) (v:Rat) := ⟨by have a := Rat.le_of_lt vn; grind,Rat.le_refl⟩
  have e := ((b.add bn).mul vbox)
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vn)
  have xeq (a b t : Rat) : (a*(v:Rat)⁻¹-b+(b-t))*(v:Rat)=a-t*(v:Rat) := by
    have m : a*(v:Rat)⁻¹*(v:Rat)=a := by rw [Rat.mul_assoc,inv,Rat.mul_one]
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
    grind
  rwa [xeq,Rat.add_mul,inv] at e

end RawThin.P3Outer
end BHPT.PathCase
