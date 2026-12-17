module
public import BHPT.PathChestFullStocks

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

/-! All denominator conventions are explicit here. In particular
a same-side pair uses b(b−1), not b². -/

def ratio (a d : Nat) : Rat := (a:Rat)/(d:Rat)

theorem ratio_value {a d : Nat} (hd : 0 < d) :
    ratio a d * d = (a:Rat) := by
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))

theorem ratio_one {a d : Nat} (hd : 0 < d) (le : a ≤ d) :
    0 ≤ ratio a d ∧ ratio a d ≤ 1 := by
  have pos := Rat.natCast_pos.mpr hd
  constructor <;> apply Rat.le_of_mul_le_mul_right _ pos
  · rw [Rat.zero_mul,ratio_value hd];exact Rat.natCast_nonneg
  · rw [Rat.one_mul,ratio_value hd];exact Rat.natCast_le_natCast.mpr le

def pEdge (b j r : Nat) := ratio (j*r) (b*b)

def sideRate (L : SideLayout b) (G : Graph (hostOrder b)) (s : Bool) :=
  ratio (2*sideStock L G s) (b*(b-1))

def crossRate (L : SideLayout b) (G : Graph (hostOrder b)) :=
  ratio (crossStock L G) (b*b)

def slotRate (b r W N : Nat) : Role → Rat
  | .x => ratio W N
  | .y => ratio W N
  | .z => ratio r b

theorem p_exact (hb : 0 < b) : pEdge b j r*b*b = (j:Rat)*r := by
  rw [pEdge,Rat.mul_assoc,←Rat.natCast_mul,ratio_value (Nat.mul_pos hb hb),Rat.natCast_mul]

theorem supplied_profile (hb : 0 < b) (hn : 0 < N) (hn' : W ≤ N) (hr : r ≤ b) :
    ChestProfile b j r (W*W) (N*N) (pEdge b j r) (slotRate b r W N) := by
  refine ⟨p_exact hb,ratio_value hb,?_,?_⟩
  · change ratio W N * ratio W N * ((N*N:Nat):Rat) = ((W*W:Nat):Rat)
    rw [Rat.natCast_mul,Rat.natCast_mul]
    calc
      _ = (ratio W N*N)*(ratio W N*N) := by grind only
      _ = _ := by rw [ratio_value hn]
  · intro c
    cases c
    · exact ratio_one hn hn'
    · exact ratio_one hn hn'
    · exact ratio_one hb hr

theorem cross_capacity (L : SideLayout b) (G : Graph (hostOrder b)) :
    crossStock L G ≤ b*b := by
  have nd := L.crossing_nd G
  have s := nd.length_le_of_subset (l₂:=grid (List.finRange b) (List.finRange b))
    (fun _ _ => grid_mem.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩)
  rwa [grid_size,List.length_finRange] at s

theorem side_capacity (L : SideLayout b) (G : Graph (hostOrder b)) (s : Bool) :
    2*sideStock L G s ≤ b*(b-1) := by
  let H := SideLayout.induced G (FStock.embed L s)
  have q := H.nodup.length_le_of_subset (l₂:=Edge.complete b) (fun e _ => Edge.mem_complete e)
  rw [Edge.length_complete] at q
  rw [←Edge.twice_capacity]
  exact Nat.mul_le_mul_left _ q

end BHPT.PathCase.StageG
