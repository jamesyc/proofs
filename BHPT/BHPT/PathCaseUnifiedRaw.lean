module
public import BHPT.PathCaseParityRawTransfer

@[expose] public section

/-! A1/A2 and raw parity inflow are selected on one common tape. This
version uses the whole raw protected Q (except the fixed exclusions)
and so requires the same full protected-edge survival used to bound
the actual physical symmetric difference in A. -/

namespace BHPT.PathCase
open Coins Nibble TerminalMoments
variable {v g : Nat}

inductive UnifiedRaw (v g : Nat)
  | read (q : RawQuery v g)
  | incoming (x : Fin v)

namespace UnifiedRaw
variable (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)

noncomputable def rows : UnifiedRaw v g→List (TestTerm (RawAddress v g))
  | .read t => t.rows
  | .incoming x => ParityRaw.slab L excluded x

def count (ω : RawAddress v g→Bool) : UnifiedRaw v g→Nat
  | .read t => t.actual ω
  | .incoming x => (ParityRaw.hits L excluded ω x).length

def prediction (p : Rat) (s : Fin g→Rat) : UnifiedRaw v g→Rat
  | .read t => t.forecast p s
  | .incoming x => ParityRaw.forecast L excluded p s x

/-- A concrete test family: all original mixed/column queries
together with every actual parity-target inflow row. -/
def prelist (Q : List (RawQuery v g)) : List (UnifiedRaw v g) :=
  Q.map .read ++ (List.finRange v).map .incoming

@[simp] theorem read_mem (Q : List (RawQuery v g)) (t : RawQuery v g) :
    UnifiedRaw.read t∈prelist Q ↔ t∈Q := by
  simp [prelist,List.mem_map]

@[simp] theorem incoming_mem (Q : List (RawQuery v g)) (x : Fin v) :
    UnifiedRaw.incoming x∈prelist Q := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩

theorem actual_eq (ω : RawAddress v g→Bool) (t : UnifiedRaw v g) :
    score (rows L excluded t) ω=(count L excluded ω t:Rat)*(v:Rat)⁻¹ := by
  cases t with
  | read t => exact t.score_exact ω
  | incoming x => exact ParityRaw.score_actual L excluded ω x

theorem prediction_eq (p : Rat) (s : Fin g→Rat) (t : UnifiedRaw v g) :
    expectation (rawLaw p s) (rawAddresses v g) (score (rows L excluded t))=
      prediction L excluded p s t := by
  cases t with
  | read t => exact t.forecast_exact p s
  | incoming x => exact ParityRaw.forecast_actual L excluded p s x

theorem rows_le (b : Nat) (g0 : g≤b*v) (l0 : L.count≤b*v) (b0 : 0<b) (t : UnifiedRaw v g) :
    (rows L excluded t).length≤b*v := by
  cases t with
  | read t => cases t with
    | neighbors C => exact Nat.le_trans C.slab_length (Nat.le_mul_of_pos_left _ b0)
    | column C =>
      have ix := C.rowsDistinct.length_le_of_subset
        (show C.rows⊆List.finRange g from fun _ _ => List.mem_finRange _)
      rw [List.length_finRange] at ix
      exact Nat.le_trans (by simpa only [rows,RawQuery.rows,RawColumn.slab,List.length_map] using ix) g0
  | incoming x =>
    rw [rows,ParityRaw.slab,List.length_map,List.length_attach]
    unfold ParityRaw.candidates
    exact Nat.le_trans (List.length_filter_le ..) (by simpa only [List.length_finRange] using l0)

theorem rows_quality (k : Nat) (k2 : 2≤k) (t : UnifiedRaw v g)
    (ok : ∀ q, t=.read q → q.rank≤k) (r : TestTerm (RawAddress v g))
    (hr : r∈rows L excluded t) : r.weight≤1/(v:Rat) ∧ r.bits.length≤k := by
  cases t with
  | read t => cases t with
    | neighbors C =>
      have h := ok (.neighbors C) rfl
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨by simp [RawStar.term,Rat.div_def],(C.bits_length x).symm ▸ h⟩
    | column C =>
      have h := ok (.column C) rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      refine ⟨by simp [RawColumn.term,RawColumn.unitWeight,Rat.div_def],?_⟩
      simpa only [RawQuery.rank,RawColumn.term,RawColumn.bits,List.length_map] using h
  | incoming x =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨by simp [ParityRaw.term,Rat.div_def],by simpa [ParityRaw.term,ParityRaw.bits] using k2⟩

theorem rows_read (B : Nat) (B0 : 0<B)
    (p0 : ∀ x,L.parentCount x≤B) (g0 : ∀ i,L.guestCount i≤B)
    (t : UnifiedRaw v g) (a : RawAddress v g) :
    ((rows L excluded t).filter (·.inspects a)).length≤B := by
  cases t with
  | read t => cases t with
    | neighbors C => exact Nat.le_trans (C.slab_reads a) B0
    | column C => exact Nat.le_trans (C.slab_reads a) B0
  | incoming x => exact ParityRaw.reads L excluded x a B p0 g0

/-- All bounded-order tests and all raw parity-inflow rows use a
single genuine independent protected tape. The cutoff allows repeated
read widths for the parity rows, while ordinary A1/A2 remain read-once. -/
theorem choose_actual (K k b B : Nat) (k2 : 2≤k) (b0 : 0<b) (B0 : 0<B)
    (z p : Rat) (s : Fin g→Rat) (z0 : 0<z) (hp : 0≤p ∧ p≤1) (hs : ∀ i,0≤s i ∧ s i≤1)
    (Q : List (RawQuery v g)) (sizes : Q.length+v≤v^K)
    (ranks : ∀ q∈Q,q.rank≤k) (count : L.count≤b*v) (guests : g≤b*v)
    (P : ∀ x,L.parentCount x≤B) (G : ∀ i,L.guestCount i≤B)
    (read : B≤(AtomPrep.PinMerge.sampleScale v)^2) (big : sidesCutoff K k b z≤v) :
    ∃ ω∈outcomes (rawAddresses v g),
      (∀ t∈Q,ParityOrientation.Close z ((t.actual ω:Rat)*(v:Rat)⁻¹-t.forecast p s)) ∧
      ∀ x, ParityOrientation.Close z (((ParityRaw.hits L excluded ω x).length:Rat)*(v:Rat)⁻¹-
        ParityRaw.forecast L excluded p s x) := by
  obtain ⟨ω,ho,J⟩ := choose_repeated_at_cutoff K k b z z0 v big
    (rawAddresses v g) (rawLaw p s) (prelist Q) (rows L excluded)
    (allAddr_nd _ _) (rawLaw_valid _ _ hp hs)
    (by simpa only [prelist,List.length_append,List.length_map,List.length_finRange] using sizes)
    (fun t _ => rows_le L excluded b guests count b0 t)
    (fun t ht r hr => rows_quality L excluded k k2 t
      (fun q e => ranks q (read_mem Q q |>.mp (e ▸ ht))) r hr)
    (fun t _ a _ => Nat.le_trans (rows_read L excluded B B0 P G t a) read)
  refine ⟨ω,ho,?_,?_⟩
  · intro t ht
    have q := J (.read t) ((read_mem Q t).mpr ht)
    simpa only [actual_eq,prediction_eq,ParityOrientation.Close,UnifiedRaw.count,prediction] using q
  · intro x
    have q := J (.incoming x) (incoming_mem Q x)
    simpa only [actual_eq,prediction_eq,ParityOrientation.Close,UnifiedRaw.count,prediction] using q

end UnifiedRaw
end BHPT.PathCase
