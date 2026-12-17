module
public import BHPT.PathCaseUnifiedRaw
public import BHPT.PathCaseATransfer

@[expose] public section

/-! The Stage-B graph is the literal A remainder. The raw incoming
rows, common-neighbor rows, and measured edit charges all read the
same tape. Numerical calibration is isolated to explicit scalar tests. -/

namespace BHPT.PathCase.ParityOrientation
open Coins SmallCore
variable {v g : Nat}
variable (L : LeafRoster v g) (H : Graph v)

def singleStar (a : Fin L.count) : RawStar v g :=
  ⟨[L.parent a],[(L.guest a,true)],by simp,by simp⟩

def pairStar {a b : Fin L.count} (h : L.apart a b) : RawStar v g :=
  ⟨[L.parent a,L.parent b],[(L.guest a,true),(L.guest b,true)],by simp [h.2],by simp [h.1]⟩

theorem singleStar_actual (a : Fin L.count) :
    (List.finRange v).countP ((singleStar L a).actualMask H L.allowed)=(tips L H a).length := by
  rw [List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [RawStar.actualMask_spec]
  simp only [singleStar,List.mem_singleton,forall_eq,decide_eq_true_eq]
  rw [raw_iff_adj]
  exact and_comm

theorem pairStar_actual {a b : Fin L.count} (h : L.apart a b) :
    (List.finRange v).countP ((pairStar L h).actualMask H L.allowed)=(joints L H a b).length := by
  rw [List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [RawStar.actualMask_spec]
  simp only [pairStar,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq]
  constructor
  · intro J
    exact ⟨(raw_iff_adj L H).mpr ⟨J.2 _ (.inl rfl),J.1 _ (.inl rfl)⟩,
      (raw_iff_adj L H).mpr ⟨J.2 _ (.inr rfl),J.1 _ (.inr rfl)⟩⟩
  · rintro ⟨A,B⟩
    have A' := (raw_iff_adj L H).mp A
    have B' := (raw_iff_adj L H).mp B
    refine ⟨?_,?_⟩
    · intro y hy
      rcases hy with rfl|rfl
      · exact A'.2
      · exact B'.2
    · intro p hp
      rcases hp with rfl|rfl
      · exact A'.1
      · exact B'.1

/-- Convert normalized observed/forecast error into absolute
counting units, still using the full actual host size. -/
theorem count_from_close (n k : Nat) (n0 : 0<n) (z expected : Rat)
    (c : Close z ((k:Rat)*(n:Rat)⁻¹-expected)) :
    (expected-z)*(n:Rat)≤(k:Rat) ∧ (k:Rat)≤(expected+z)*(n:Rat) := by
  have p := Rat.natCast_pos.mpr n0
  have nz := Rat.ne_of_gt p
  have base : (((k:Rat)*(n:Rat)⁻¹)-expected)*(n:Rat)=(k:Rat)-expected*(n:Rat) := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.mul_assoc,Rat.inv_mul_cancel _ nz,Rat.mul_one,
      Rat.sub_eq_add_neg]
  have U := Rat.mul_lt_mul_of_pos_right c.2 p
  have V := Rat.mul_lt_mul_of_pos_right c.1 p
  rw [base] at U V
  rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.add_mul]
  constructor <;> grind

def LiftA (z p : Rat) (s : Fin g→Rat) (ω : RawAddress v g→Bool) (C : RawStar v g) : Prop :=
  Close z (((C.hits ω).length:Rat)*(v:Rat)⁻¹-C.forecast p s)

theorem singleStar_bounds (z p : Rat) (s : Fin g→Rat) (ω : RawAddress v g→Bool)
    (h0 : 0<v) (r e : Nat) (a : Fin L.count)
    (ed : ∀ x,edgeIncidence x (Remove (rawGraph ω) H)+edgeIncidence x (Remove H (rawGraph ω))≤r)
    (ms : ∀ i,edits (List.finRange v) (rawAllowed ω i) (L.allowed i)≤e)
    (data : LiftA z p s ω (singleStar L a)) :
    ((singleStar L a).forecast p s-z)*(v:Rat)-((r+e:Nat):Rat)≤((tips L H a).length:Rat) ∧
      ((tips L H a).length:Rat)≤((singleStar L a).forecast p s+z)*(v:Rat)+((r+e:Nat):Rat) := by
  have h := (singleStar L a).actualA1_from_raw ω H L.allowed r e (fun x _ => ed x) (fun i _ => ms i.1)
  dsimp only at h
  rw [singleStar_actual L H] at h
  have Q := count_from_close _ _ h0 _ _ data
  have h1 := Rat.natCast_le_natCast.mpr h.1
  have h2 := Rat.natCast_le_natCast.mpr h.2
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,Rat.natCast_add,singleStar] at h1 h2 Q ⊢
  refine ⟨?_,?_⟩
  · apply Rat.sub_right_le_iff_le_add.mpr
    exact Rat.le_trans Q.1 h1
  · exact Rat.le_trans h2 (Rat.add_le_add_right.mpr Q.2)

theorem pairStar_bounds (z p : Rat) (s : Fin g→Rat) (ω : RawAddress v g→Bool)
    (h0 : 0<v) (r e : Nat) (a b : Fin L.count) (A : L.apart a b)
    (ed : ∀ x,edgeIncidence x (Remove (rawGraph ω) H)+edgeIncidence x (Remove H (rawGraph ω))≤r)
    (ms : ∀ i,edits (List.finRange v) (rawAllowed ω i) (L.allowed i)≤e)
    (data : LiftA z p s ω (pairStar L A)) :
    ((pairStar L A).forecast p s-z)*(v:Rat)-((2*r+2*e:Nat):Rat)≤((joints L H a b).length:Rat) ∧
      ((joints L H a b).length:Rat)≤((pairStar L A).forecast p s+z)*(v:Rat)+((2*r+2*e:Nat):Rat) := by
  have w := (pairStar L A).actualA1_from_raw ω H L.allowed r e (fun x _ => ed x) (fun i _ => ms i.1)
  dsimp only at w
  rw [pairStar_actual L H] at w
  have Q := count_from_close _ _ h0 _ _ data
  have h1 := Rat.natCast_le_natCast.mpr w.1
  have h2 := Rat.natCast_le_natCast.mpr w.2
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_add,pairStar] at h1 h2 Q ⊢
  refine ⟨?_,?_⟩
  · apply Rat.sub_right_le_iff_le_add.mpr
    exact Rat.le_trans Q.1 h1
  · exact Rat.le_trans h2 (Rat.add_le_add_right.mpr Q.2)

variable (excluded : Fin v→Fin v→Bool)

theorem inbound_bounds (z p : Rat) (s : Fin g→Rat) (ω : RawAddress v g→Bool)
    (h0 : 0<v) (GC : Nat) (x : Fin v) (lost : List (Fin g))
    (guest : ∀ i,L.guestCount i≤GC)
    (safe : ∀ a : ParityRaw.Candidate L excluded x,
      ω (.inl (ParityRaw.physical L excluded a))=true → ParityRaw.physical L excluded a∈H.edges)
    (mask : ∀ i,rawAllowed ω i x=true → i∉lost → L.allowed i x=true)
    (data : Close z (((ParityRaw.hits L excluded ω x).length:Rat)*(v:Rat)⁻¹-
      ParityRaw.forecast L excluded p s x)) :
    (ParityRaw.forecast L excluded p s x-z)*(v:Rat)-((lost.length*GC:Nat):Rat)≤
      ((heads L H x).length:Rat) := by
  have Q := count_from_close _ _ h0 _ _ data
  have f := ParityRaw.hits_transfer L excluded H x lost GC guest ω safe mask
  have b := Rat.natCast_le_natCast.mpr f
  rw [Rat.natCast_add] at b
  grind

end BHPT.PathCase.ParityOrientation
