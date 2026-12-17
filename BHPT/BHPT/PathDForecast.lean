module
public import BHPT.PathDCatalogue

@[expose] public section

/-! All hypotheses here concern the fixed preselection state: the old
anchors, vacancies, graph, and explicit deterministic product means.
Rows and columns can have different budgets after trimming. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

variable (R : Resources (eligible D) q)

def horizontal (P : DPair.Probe b j) := P.mean (DPair.across j b) (eligible D) R.mass
def columnMean (P : DPair.Probe j b) := P.mean (down j b) (eligible D) R.mass

structure Forecast (before : Role→Rat) (d w u r v o a χ z : Rat) : Prop where
  active : ∀ i k s,D.old i k s ≠ L.special
  pure : ∀ c A, Admissible c A →
    Near (((List.finRange b).countP (condition (A.map (aimBit L G c)))):Rat)
      (predict (StageG.rate (j:=j) (fun _ => d) d before) (A.map (aimed c))) u
  lines : ∀ i c A, Admissible c A → A.length≤7 →
    Near (horizontal D R (line D i c A))
      (predict (StageG.rate (fun _ => d) d before) (mixedWord i c A)) (u-R.rowErr)
  verticals : ∀ W, SignedWord W →
    Near (columnMean D R (vertical D W)) (guestProduct j before W) (r-R.colErr)
  old : ∀ x s y, G.Adj x (FStock.named L s y) →
    Near (columnMean D R (oldCross D x s y)) o (a-R.colErr)
  common : ∀ i (A : List V),A.Nodup → A.length≤2 → (∀ x∈A,x≠L.special) →
    Near (horizontal D R (poolLine D i false A)+horizontal D R (poolLine D i true A))
      (w*d^A.length) (v-(R.rowErr+R.rowErr))
  anchors : ∀ i x, x≠L.special → D.before i x=true →
    Near (oldNeighbors D i x + (horizontal D R (pickedLine L G i false x)+
      horizontal D R (pickedLine L G i true x))) χ (z-(R.rowErr+R.rowErr))

variable {D R} {before : Role→Rat} {d w u r v o a χ z : Rat}
  (h : Forecast D R before d w u r v o a χ z)

include h in
theorem reselect (P : ∀ i,L.DIndexReceipt (D.before i) q) :
    Forecast (replacePick D P) R before d w u r v o a χ z :=
  ⟨h.active,h.pure,h.lines,h.verticals,h.old,h.common,h.anchors⟩

private theorem close {A B C s t : Rat} (f : Near A B s) (g : Near B C (t-s)) : Near A C t :=
  (f.combine g).grow (by grind only)

variable (realised : R.Scored (catalogue D) (table D))

include h realised in
theorem tracks_of_forecast :
    tracks L G D.pending (freeWalls D) (StageG.rate (fun _ => d) d before) u := by
  intro W hW
  obtain ⟨c,A,ha,rfl|⟨i,hl,rfl⟩⟩ := hW
  · rw [pure_count]
    exact h.pure c A ha
  · rw [←mixed_count]
    exact close (realised.rows _ (in_line D i c hl) (line_good D i c A)) (h.lines i c A ha hl)

include h realised in
theorem rows_of_forecast : actualRows L D.pending (freeWalls D) before r := by
  intro W hw
  rw [←vertical_count]
  exact close (realised.cols _ (in_vertical D hw) (vertical_good D hw)) (h.verticals W hw)

private theorem close_sides {x y c d s : Rat}
    (a : Near x c s) (b : Near y d s) : Near (x+y) (c+d) (s+s) := by
  obtain ⟨aa,ab⟩ := a
  obtain ⟨ba,bb⟩ := b
  exact ⟨by grind only,by grind only⟩

include h realised in
theorem pools_of_forecast : Stock D w d v := by
  refine ⟨h.active,?_⟩
  intro i A ha hl ac
  have hor (s : Bool) := realised.rows _ (in_pool D i s hl)
    ⟨Nat.le_refl _,by simp [poolLine]⟩
  rw [pool_count,Rat.natCast_add]
  exact close (close_sides (hor false) (hor true)) (h.common i A ha hl ac)

include h realised in
theorem observations_of_forecast (live : Live L G) : Observation D o a χ z := by
  constructor
  · intro x y adj
    have active : y≠L.special := by
      obtain ⟨e,he,dir⟩ := adj
      have a := live.active e he
      rcases dir with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact a.2
      · exact a.1
    obtain ⟨s,k,rfl⟩ := named active
    rw [←old_count]
    exact close (realised.cols _ (in_old D x s k) (old_good D x s k)) (h.old x s k adj)
  · intro i x hx
    have hx' := Bool.and_eq_true_iff.mp hx
    have ac := h.anchors i x (of_decide_eq_true hx'.2)
      (Bool.and_eq_true_iff.mp hx'.1).1
    have hor (s : Bool) := realised.rows _ (in_picked D i s x)
      ⟨Nat.le_refl _,by simp [pickedLine]⟩
    rw [split_neighbors]
    refine close ?_ ac
    obtain ⟨up,down⟩ := close_sides (hor false) (hor true)
    unfold horizontal
    exact ⟨by grind only,by grind only⟩

include h in
theorem choose_launch (live : Live L G) (size : j+(rowsCap j b+colsCap b)≤R.N^R.K) :
    ∃ P : ∀ i,L.DIndexReceipt (D.before i) q,
      let A := replacePick D P
      Stock A w d v ∧ Observation A o a χ z ∧
      tracks L G A.pending (freeWalls A) (StageG.rate (fun _ => d) d before) u ∧
      actualRows L A.pending (freeWalls A) before r := by
  obtain ⟨lr,lc⟩ := finite_catalogue D
  have many : R.enough (catalogue D) :=
    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add lr lc) _) size
  obtain ⟨P,scored⟩ := take_labels D R (catalogue D) many
  have a := reselect h P
  exact ⟨P,pools_of_forecast a scored,observations_of_forecast a scored live,
    tracks_of_forecast a scored,rows_of_forecast a scored⟩

end BHPT.PathCase.StageG.Arm
