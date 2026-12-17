module
public import BHPT.PathDProbeReceipt

@[expose] public section

/-! Fixed-label tests across the middle guests, using a single bit for
both members of every matched pair. In particular the old anchor/free
test cannot be replaced by the product of its two realised marginals. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

def demand : Role → Bool
  | .z => true
  | _ => false

def prior (i : Fin j) (x : Site b) : Bool :=
  match x.1 with
  | .x => D.before i (FStock.named L false x.2)
  | .y => D.before i (FStock.named L true x.2)
  | .z => true

def vertical (W : List (Site b)) : DPair.Probe j b :=
  ⟨fun i => W.all (prior D i),W.map fun x => (x.2,demand x.1)⟩

def oldCross (x : V) (s : Bool) (y : Fin b) : DPair.Probe j b :=
  ⟨fun i => D.before i (FStock.named L s y) && decide (D.oldMask i x),[(y,false)]⟩

theorem vertical_good {W : List (Site b)} (h : SignedWord W) :
    (vertical D W).Good 4 := by
  simp only [vertical,DPair.Probe.Good,List.length_map,List.map_map,Function.comp_def]
  exact h

theorem old_good (x : V) (s : Bool) (y : Fin b) : (oldCross D x s y).Good 4 :=
  ⟨by change 1≤4; decide,by simp [oldCross]⟩

theorem originally (i : Fin j) (x : Site b) :
    rowTerm L D.pending (freeWalls D) i x =
      (prior D i x && (table D (i,x.2) == demand x.1)) := by
  rcases x with ⟨s,x⟩
  cases s <;> simp [rowTerm,prior,demand,vacant_at,table]

theorem vertical_count (W : List (Site b)) :
    (vertical D W).count (down j b) (table D) =
    FStock.guestCount (fun i => W.all (rowTerm L D.pending (freeWalls D) i)) := by
  unfold DPair.Probe.count FStock.guestCount
  apply congrArg (fun p => (List.finRange j).countP p)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [DPair.Probe.read,vertical,Bool.and_eq_true,List.all_eq_true,List.mem_map,
    down,originally]
  constructor
  · rintro ⟨p,u⟩ x hx
    exact ⟨p _ hx,u _ ⟨x,hx,rfl⟩⟩
  · intro h
    refine ⟨fun x hx => (h _ hx).1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (h _ hx).2

theorem old_count (x : V) (s : Bool) (y : Fin b) :
    (oldCross D x s y).count (down j b) (table D) = oldRows D x (FStock.named L s y) := by
  rw [DPair.Probe.count,oldRows,←List.countP_eq_length_filter]
  apply congrArg (fun p => (List.finRange j).countP p)
  funext i
  simp [oldCross,DPair.Probe.read,down,free_at,Bool.and_comm,Bool.and_left_comm]

end BHPT.PathCase.StageG.Arm
