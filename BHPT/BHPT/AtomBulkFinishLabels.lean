module
public import BHPT.AtomBulkFinishDimension

@[expose] public section

/-! Conditional on one job, prescribing r distinct previously unfilled
host labels costs O(K^r/v^r), directly by counting labelled tuples.
No approximate independence between positions is used. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j K : Nat} {S : Fin j → AtomTemplate v g}
    {T : List (AtomChoice S)} {w : Fin T.length → Rat}

private theorem undo_erase {z : Fin v} {A : List (Fin v)} (h : z∈A) :
    ∃ i : Fin A.length,(A.erase z).insertIdx i.val z=A := by
  induction A with
  | nil => cases h
  | cons x A ih =>
    by_cases eq : x=z
    · subst x
      exact ⟨⟨0,by simp⟩,by simp⟩
    · have q : z∈A := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      obtain ⟨i,e⟩ := ih q
      exact ⟨⟨i.val+1,by simp⟩, by
        rw [List.erase_cons_tail (by simpa using eq),List.insertIdx_succ_cons,e]⟩

def holdsAll (A X : List (Fin v)) : Bool := A.all (fun z => decide (z∈X))

theorem holdsAll_iff {A X : List (Fin v)} : holdsAll A X=true ↔ A⊆X := by
  rw [holdsAll,List.all_eq_true]
  constructor
  · intro h z hz
    exact of_decide_eq_true (h z hz)
  · intro h z hz
    exact decide_eq_true (h hz)

theorem fixed_label_count (A : List (Fin v)) (nd : A.Nodup)
    (d K : Nat) (small : d≤K) :
    (labelTuples v d).countP (holdsAll A) ≤ K^A.length * v^(d-A.length) := by
  rw [List.countP_eq_length_filter]
  induction A generalizing d with
  | nil =>
    have h := List.length_filter_le (holdsAll ([] : List (Fin v))) (labelTuples v d)
    simpa only [List.length_nil,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,label_tuple_count] using h
  | cons z A ih =>
    let F := (labelTuples v (d-1)).filter (holdsAll A)
    let G := F.flatMap fun X => (List.finRange d).map (fun i => X.insertIdx i.val z)
    let U := (labelTuples v d).filter (holdsAll (z::A))
    have sub : U⊆G := by
      intro X hx
      obtain ⟨hx,h⟩ := List.mem_filter.mp hx
      have l := label_tuple_length hx
      have mem := holdsAll_iff.mp h
      have mz : z∈X := mem (List.mem_cons_self ..)
      have rest : A⊆X.erase z := by
        intro y my
        have ne : y≠z := by rintro rfl; exact (List.nodup_cons.mp nd).1 my
        exact (List.mem_erase_of_ne ne).mpr (mem (List.mem_cons_of_mem z my))
      have len : (X.erase z).length=d-1 := (List.length_erase_of_mem mz).trans (congrArg (·-1) l)
      have table : X.erase z∈F := List.mem_filter.mpr
        ⟨len ▸ label_tuple_complete (X.erase z),holdsAll_iff.mpr rest⟩
      obtain ⟨i,eq⟩ := undo_erase mz
      exact List.mem_flatMap.mpr ⟨X.erase z,table,List.mem_map.mpr
        ⟨⟨i.val,by rw [←l]; exact i.isLt⟩,List.mem_finRange _,eq⟩⟩
    have le : U.length≤G.length := List.Nodup.length_le_of_subset ((label_tuples_distinct v d).filter _) sub
    have cap : G.length≤F.length*K := by
      apply flatMap_length_bound
      intro X _
      simpa only [List.length_map,List.length_finRange] using small
    have sm := ih (List.nodup_cons.mp nd).2 (d-1) (by omega)
    apply Nat.le_trans le
    apply Nat.le_trans cap
    apply Nat.le_trans (Nat.mul_le_mul_right K sm)
    rw [List.length_cons,Nat.pow_succ,show d-(A.length+1)=d-1-A.length by omega]
    exact Nat.le_of_eq (by rw [Nat.mul_right_comm])

def BulkJobPrice (v K r : Nat) (D : Rat) : Rat :=
  ((K^r:Nat):Rat)*(D/((v^r:Nat):Rat))

theorem BulkJobPrice.nonneg {D : Rat} (D0 : 0≤D) (v0 : 0<v) (K r : Nat) :
    0≤BulkJobPrice v K r D :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg D0
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos v0)))))

theorem AtomRealization.mem_tuple_iff {s : AtomTemplate v g} (R : AtomRealization s) (x : Fin v) :
    x∈R.tuple ↔ x∈R.slots := by
  rw [tuple,List.mem_ofFn,slots,List.mem_map]
  simp only [List.mem_finRange,true_and]

/-- Raw row positivity and the point cap need only be established
before normalization. No claim that the backup and ordinary tables use
the same assignment support. -/
structure BulkPoints (T : List (AtomChoice S)) (w : Fin T.length → Rat) (K : Nat)
    (D μ : Rat) : Prop where
  order : 0<v
  constant : 0≤D
  floor : 0<μ
  nd : T.Nodup
  nonnegative : ∀ f,0≤w f
  stock : ∀ a,μ≤atomRawMass T a w
  rank : ∀ a,(S a).free≤K
  point : ∀ a, ∀ f∈jobCandidateIDs T a, ((v^(S a).free:Nat):Rat)*w f ≤ D

variable {D μ : Rat}
theorem BulkPoints.pos (R : BulkPoints T w K D μ) (a : Fin j) : 0<atomRawMass T a w :=
  by have p := R.floor; have q := R.stock a; grind

theorem BulkPoints.scale (R : BulkPoints T w K D μ) : 0≤D/μ :=
  Rat.mul_nonneg R.constant (Rat.le_of_lt (Rat.inv_pos.mpr R.floor))

theorem BulkPoints.atJob (R : BulkPoints T w K D μ) (a : Fin j)
    (f : Fin T.length) (h : f∈jobCandidateIDs T a) :
    normalizedAtomWeight T w f ≤ (D/μ)/((v^(S a).free:Nat):Rat) := by
  have x := normalized_tuple_upper T a w R.nonnegative D μ R.floor (R.stock a) (R.point a) f h
  have step := tuple_power_credit R.order (Nat.le_refl (S a).free) _ _ x
  simpa only [Nat.sub_self,Nat.pow_zero,Rat.natCast_ofNat,Rat.one_mul] using step

theorem BulkPoints.individual (R : BulkPoints T w K D μ)
    (positive : ∀ a,0<(S a).free) (f : Fin T.length) :
    normalizedAtomWeight T w f ≤ (D/μ)/(v:Rat) := by
  let a := T[f.val].1
  have hf : f∈jobCandidateIDs T a := List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true rfl⟩
  have h := R.atJob a f hf
  have h' : (v:Rat)≤((v^(S a).free:Nat):Rat) := Rat.natCast_le_natCast.mpr (Nat.le_pow (positive a))
  exact Rat.le_trans h (div_le_of_denominator R.scale (Rat.natCast_pos.mpr R.order) h')

theorem bulk_event_zero {α : Type} (F : List α) (p : α→Rat) (P : α→Prop)
    (absent : ∀ x∈F,¬P x) : eventMass F p P=0 := by
  classical
  unfold eventMass
  rw [List.map_congr_left (g := fun _ => (0:Rat)) (fun x hx => ite_eq_right (absent x hx))]
  rw [rat_sum_const,Rat.mul_zero]

/-- Require every member of a fixed list of labels to be a genuinely
new image. The count is valid even if the labels are not attached to
particular roles in advance or fewer positions than labels exist. -/
theorem BulkPoints.newLabels (R : BulkPoints T w K D μ) (a : Fin j)
    (P : Fin T.length → Prop) (A : List (Fin v)) (nd : A.Nodup)
    (hit : ∀ f∈jobCandidateIDs T a,P f→A⊆T[f.val].2.slots) :
    eventMass (jobCandidateIDs T a) (normalizedAtomWeight T w) P ≤
      BulkJobPrice v K A.length (D/μ) := by
  let d := (S a).free
  let W := candidateAtJob T a w (R.pos a)
  let F := jobCandidateIDs T a
  have agree : ∀ f∈F,T[f.val]=(⟨a,W f⟩ : AtomChoice S) :=
    fun f h => candidate_at_job_exact T a w (R.pos a) h
  have cover (f : Fin T.length) (h : f∈F) (hf : P f) : A⊆(W f).tuple := by
    have sub := hit f h hf
    rw [agree f h] at sub
    exact fun {x} hx => ((W f).mem_tuple_iff x).mpr (sub hx)
  by_cases small : A.length≤d
  · let C := (D/μ)/((v^d:Nat):Rat)
    have vd : 0<((v^d:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos R.order)
    have c0 : 0≤C := Rat.mul_nonneg R.scale (Rat.le_of_lt (Rat.inv_pos.mpr vd))
    have eq : ((v^d:Nat):Rat)*C=D/μ := by
      rw [Rat.mul_comm]
      exact Rat.div_mul_cancel (Rat.ne_of_gt vd)
    have h := event_mass_tuple_credit F (fun f => (W f).tuple) (normalizedAtomWeight T w) d
      (fun f _ => by unfold d; rw [←(W f).tuple_length]; exact label_tuple_complete _)
      (candidate_tuple_injection T a F ((List.nodup_finRange _).filter _) R.nd W agree)
      (holdsAll A) P (fun f hf good => holdsAll_iff.mpr (cover f hf good))
      C c0 (R.atJob a)
    have nb := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (fixed_label_count A nd d K (R.rank a))) c0
    rw [Rat.natCast_mul,Rat.mul_assoc] at nb
    exact Rat.le_trans h (Rat.le_trans nb (Rat.mul_le_mul_of_nonneg_left
      (tuple_power_credit R.order small C (D/μ) (by rw [eq]; exact Rat.le_refl)) Rat.natCast_nonneg))
  · have none : ∀ f∈F,¬P f := by
      intro f hf good
      have e := nd.length_le_of_subset (cover f hf good)
      rw [AtomRealization.tuple_length] at e
      exact small e
    rw [bulk_event_zero F _ P none]
    exact BulkJobPrice.nonneg R.scale R.order _ _

/-- The two lower-order incidence requirements on the actual placed
boundary. They respectively exclude a too large nonhub attachment list
and too many components simultaneously linking a prescribed host pair. -/
structure BulkBoundaryCap (S : Fin j → AtomTemplate v g) (t : Nat) : Prop where
  guest : ∀ (i : Fin g) (x : Fin v), count (List.finRange j)
    (fun a => atomDeficitMask S (.inl i) a && atomDeficitMask S (.inr x) a) ≤ t
  linked : ∀ (x y : Fin v),x≠y → count (List.finRange j)
    (fun a => atomDeficitMask S (.inr x) a && atomDeficitMask S (.inr y) a) ≤ t

/-- Count a simultaneous event across a true family of jobs. Every
contributing tuple must satisfy the job restriction and contain the
specified labels. We use this for r=1,2,3; the lemma itself is uniform. -/
theorem BulkPoints.family (R : BulkPoints T w K D μ)
    (P : Fin T.length → Prop) (A : List (Fin v)) (nd : A.Nodup)
    (mask : Fin j→Bool) (bound : Nat)
    (card : count (List.finRange j) mask ≤ bound)
    (hit : ∀ f, P f→mask T[f.val].1=true ∧ A⊆T[f.val].2.slots) :
    eventMass (List.finRange T.length) (normalizedAtomWeight T w) P ≤
      (bound:Rat)*BulkJobPrice v K A.length (D/μ) := by
  classical
  let Jobs := (List.finRange j).filter mask
  let p := normalizedAtomWeight T w
  let b := fun f => if P f then p f else 0
  have h := bulk_disintegrate T b Jobs ((List.nodup_finRange _).filter mask)
  have e : eventMass (List.finRange T.length) b (fun f => T[f.val].1∈Jobs) =
      eventMass (List.finRange T.length) p P := by
    unfold eventMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro f _
    by_cases hp : P f
    · have hj : T[f.val].1∈Jobs := List.mem_filter.mpr ⟨List.mem_finRange _,(hit f hp).1⟩
      simp only [b,hp,hj,ite_true]
    · simp [b,hp]
  rw [←e,←h]
  have le := rat_sum_map_le Jobs
    (fun a => ((jobCandidateIDs T a).map b).sum)
    (fun _ => BulkJobPrice v K A.length (D/μ))
    (fun a _ => R.newLabels a P A nd (fun f _ hf => (hit f hf).2))
  rw [rat_sum_const] at le
  exact Rat.le_trans le (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr card) (BulkJobPrice.nonneg R.scale R.order _ _))

end BHPT.AtomPrep
