module
public import BHPT.PathCaseParityMoments
public import BHPT.PathCaseRawColumns

@[expose] public section

/-! Actual parity inflow from an independently drawn protected
physical stock and its raw guest masks. An arbitrary fixed omitted
set (diagonal, skeleton and other explicitly debited edges) is
charged in the list of eligible true leaf IDs, before seeing the tape. -/

namespace BHPT.PathCase.ParityRaw
open Coins Nibble TerminalMoments SmallCore
variable {v g : Nat}
variable (L : LeafRoster v g) (excluded : Fin v → Fin v → Bool)

def candidates (x : Fin v) : List (Fin L.count) :=
  (List.finRange L.count).filter fun a => decide (L.parent a≠x) && !(excluded (L.parent a) x)

abbrev Candidate (x : Fin v) := {a // a∈candidates L excluded x}

theorem candidate_ne {x : Fin v} (a : Candidate L excluded x) : L.parent a.val≠x := by
  have t := (List.mem_filter.mp a.property).2
  exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp t).1

theorem candidate_legal {x : Fin v} (a : Candidate L excluded x) : excluded (L.parent a.val) x=false := by
  have t := (List.mem_filter.mp a.property).2
  have u := (Bool.and_eq_true_iff.mp t).2
  cases e : excluded (L.parent a.val) x <;> simp [e] at u ⊢

def physical {x : Fin v} (a : Candidate L excluded x) : Edge v :=
  Edge.ofDistinct (L.parent a.val) x (candidate_ne L excluded a)

def bits {x : Fin v} (a : Candidate L excluded x) : List (RawAddress v g × Bool) :=
  [(.inl (physical L excluded a),true),(.inr (L.guest a.val,x),true)]

def term {x : Fin v} (a : Candidate L excluded x) : TestTerm (RawAddress v g) :=
  ⟨bits L excluded a, (v:Rat)⁻¹, RawColumn.unitWeight_nonneg v⟩

def slab (x : Fin v) : List (TestTerm (RawAddress v g)) :=
  (candidates L excluded x).attach.map (term L excluded)

theorem bits_nd {x : Fin v} (a : Candidate L excluded x) :
    ((bits L excluded a).map Prod.fst).Nodup := by simp [bits]

theorem bits_legal {x : Fin v} (a : Candidate L excluded x) : (bits L excluded a).map Prod.fst⊆rawAddresses v g := by
  intro p hp
  simp only [bits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact allAddr_edge (Edge.mem_complete _)
  · exact allAddr_slot _ _

theorem forecast_one (p : Rat) (s : Fin g→Rat) {x : Fin v} (a : Candidate L excluded x) :
    expectation (rawLaw p s) (rawAddresses v g) (term L excluded a).score =
      (v:Rat)⁻¹*(p*s (L.guest a.val)) := by
  change expectation _ _ (fun ω => (v:Rat)⁻¹*indicator (takes (bits L excluded a) ω)) = _
  rw [exp_scale,joint_event (rawLaw p s) (rawAddresses v g) (bits L excluded a)
    (allAddr_nd _ _) (bits_nd L excluded a) (bits_legal L excluded a)]
  simp [bits,prescribedWeight,rawLaw,Rat.mul_one]

def forecast (p : Rat) (s : Fin g→Rat) (x : Fin v) : Rat :=
  ((candidates L excluded x).map (fun a => (v:Rat)⁻¹*(p*s (L.guest a)))).sum

theorem forecast_actual (p : Rat) (s : Fin g→Rat) (x : Fin v) :
    expectation (rawLaw p s) (rawAddresses v g) (score (slab L excluded x)) =
      forecast L excluded p s x := by
  unfold slab forecast
  have eq : score ((candidates L excluded x).attach.map (term L excluded)) =
      fun ω => ((candidates L excluded x).attach.map (fun a => (term L excluded a).score ω)).sum := by
    funext ω
    simp only [score,List.map_map,Function.comp_def]
  rw [eq,expectation_sum,List.map_congr_left (fun a _ => forecast_one L excluded p s a)]
  have k := congrArg (fun W => (W.map (fun a => (v:Rat)⁻¹*(p*s (L.guest a)))).sum)
    (List.attach_map_subtype_val (candidates L excluded x))
  rw [List.map_map] at k
  exact k

theorem forecast_lower (p : Rat) (s : Fin g→Rat) (x : Fin v) (p0 : 0≤p)
    (s0 : Rat) (hs : ∀ i,s0≤s i) :
    ((candidates L excluded x).length:Rat) * ((v:Rat)⁻¹*(p*s0))≤forecast L excluded p s x := by
  unfold forecast
  rw [←rat_sum_const (candidates L excluded x) ((v:Rat)⁻¹*(p*s0))]
  apply rat_sum_map_le
  intro a _
  exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (hs (L.guest a)) p0)
    (RawColumn.unitWeight_nonneg v)

def hits (ω : RawAddress v g→Bool) (x : Fin v) : List (Candidate L excluded x) :=
  (candidates L excluded x).attach.filter fun a => takes (bits L excluded a) ω

theorem score_actual (ω : RawAddress v g→Bool) (x : Fin v) :
    score (slab L excluded x) ω=((hits L excluded ω x).length:Rat)*(v:Rat)⁻¹ := by
  unfold slab hits
  rw [score,List.map_map]
  change (((candidates L excluded x).attach).map
    (fun a => (v:Rat)⁻¹*indicator (takes (bits L excluded a) ω))).sum=_
  rw [rat_sum_map_scale]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,Rat.mul_comm]

theorem hit_bits (ω : RawAddress v g→Bool) {x : Fin v} {a : Candidate L excluded x}
    (h : a∈hits L excluded ω x) :
    ω (.inl (physical L excluded a))=true ∧ rawAllowed ω (L.guest a.val) x=true := by
  have q := (List.mem_filter.mp h).2
  simpa [bits,takes,validBit,rawAllowed] using q

/-- The maximum number of reads is the larger of the parent
multiplicity and guest multiplicity, not a product of them. -/
theorem reads (x : Fin v) (p : RawAddress v g) (B : Nat)
    (hp : ∀ z,L.parentCount z≤B) (hg : ∀ i,L.guestCount i≤B) :
    ((slab L excluded x).filter (·.inspects p)).length≤B := by
  classical
  unfold slab
  rw [List.filter_map,List.length_map]
  let A := candidates L excluded x
  let q := (fun t : TestTerm (RawAddress v g) => t.inspects p) ∘ (term L excluded : Candidate L excluded x → _)
  change (A.attach.filter q).length≤B
  let W := (A.attach.filter q).map Subtype.val
  have nd : W.Nodup := by
    have d : W.Sublist (A.attach.map Subtype.val) := List.filter_sublist.map _
    rw [List.attach_map_subtype_val] at d
    exact d.nodup ((List.nodup_finRange _).filter _)
  by_cases h : ∃ a, q a=true
  · obtain ⟨a0,h0⟩ := h
    cases p with
    | inl e =>
      have eq {a : Candidate L excluded x} (ha : q a=true) : e=physical L excluded a := by
        have h := TestTerm.inspects_iff.mp ha
        simpa [term,bits,eq_comm] using h
      have sub : W⊆(List.finRange L.count).filter (fun a => L.parent a == L.parent a0.val) := by
        intro a ha
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
        let U : RealLeafEdge v := ⟨L.parent u.val,x,candidate_ne L excluded u⟩
        let V : RealLeafEdge v := ⟨L.parent a0.val,x,candidate_ne L excluded a0⟩
        have e' : U.image=V.image := (eq (List.mem_filter.mp hu).2).symm.trans (eq h0)
        rcases ParityOrientation.image_eq U V e' with d|d
        · exact List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr d.1⟩
        · exact False.elim (U.ne d.1)
      have b := Nat.le_trans (nd.length_le_of_subset sub)
        (by simpa only [LeafRoster.parentCount,List.countP_eq_length_filter] using hp (L.parent a0.val))
      simpa only [W,List.length_map] using b
    | inr ix =>
      have eq {a : Candidate L excluded x} (ha : q a=true) : ix=(L.guest a.val,x) := by
        have h := TestTerm.inspects_iff.mp ha
        simpa [term,bits,eq_comm] using h
      have sub : W⊆(List.finRange L.count).filter (fun a => L.guest a == ix.1) := by
        intro a ha
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
        exact List.mem_filter.mpr ⟨List.mem_finRange _,
          beq_iff_eq.mpr (congrArg Prod.fst (eq (List.mem_filter.mp hu).2)).symm⟩
      have b := Nat.le_trans (nd.length_le_of_subset sub)
        (by simpa only [LeafRoster.guestCount,List.countP_eq_length_filter] using hg ix.1)
      simpa only [W,List.length_map] using b
  · have z : A.attach.filter q=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact h ⟨a,(List.mem_filter.mp ha).2⟩
    simp [z]

/-- One protected tape supplies every raw inflow count at the
effective local cutoff. Later stock reconciliation must retain
that chosen tape, not draw a fresh physical stock. -/
theorem choose (K b B : Nat) (z p : Rat) (s : Fin g→Rat)
    (z0 : 0<z) (p0 : 0≤p ∧ p≤1) (hs : ∀ i,0≤s i ∧ s i≤1)
    (big : sidesCutoff K 2 b z≤v) (count : L.count≤b*v)
    (tests : v≤v^K) (h : B≤(AtomPrep.PinMerge.sampleScale v)^2)
    (hp : ∀ x,L.parentCount x≤B) (hg : ∀ i,L.guestCount i≤B) :
    ∃ ω∈outcomes (rawAddresses v g),∀ x,
      ParityOrientation.Close z (((hits L excluded ω x).length:Rat)*(v:Rat)⁻¹-forecast L excluded p s x) := by
  obtain ⟨ω,hω,a⟩ := choose_repeated_at_cutoff K 2 b z z0 v big (rawAddresses v g) (rawLaw p s)
    (List.finRange v) (slab L excluded) (allAddr_nd _ _) (rawLaw_valid _ _ p0 hs)
    (by simpa only [List.length_finRange] using tests)
    (fun x _ => by
      rw [slab,List.length_map,List.length_attach]
      unfold candidates
      exact Nat.le_trans (List.length_filter_le ..) (by simpa only [List.length_finRange] using count))
    (fun x _ t ht => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      simp [term,bits,Rat.div_def])
    (fun x _ e _ => Nat.le_trans (reads L excluded x e B hp hg) h)
  refine ⟨ω,hω,fun x => ?_⟩
  have k := a x (List.mem_finRange _)
  simpa only [ParityOrientation.Close,score_actual,forecast_actual] using k

end BHPT.PathCase.ParityRaw
