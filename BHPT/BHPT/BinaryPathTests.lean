module
public import BHPT.BinaryOrientationTests

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

noncomputable def neighborTag (R : Graph v) (u x : Fin v) (h : R.Adj u x) : EdgeTag v :=
  Classical.choose (neighbor_tag_exact.mp h)

theorem neighborTag_mem (R : Graph v) (u x : Fin v) (h : R.Adj u x) :
    neighborTag R u x h∈incidentTags R u :=
  (Classical.choose_spec (neighbor_tag_exact.mp h)).1

theorem neighborTag_arc (R : Graph v) (u x : Fin v) (h : R.Adj u x) :
    (neighborTag R u x h).arc=(u,x) :=
  Prod.ext (incident_tag_tail (neighborTag_mem R u x h)) (Classical.choose_spec (neighbor_tag_exact.mp h)).2

variable (R) (y z : Fin v)

abbrev CommonNeighbor := {x : Fin v // x∈retainedNeighbors R y z}

noncomputable def frontTag (x : CommonNeighbor R y z) : EdgeTag v :=
  neighborTag R y x.val (retained_neighbor_mem.mp x.property).1

noncomputable def backTag (x : CommonNeighbor R y z) : EdgeTag v :=
  neighborTag R x.val z (Graph.adj_symm R (retained_neighbor_mem.mp x.property).2)

theorem frontArc (x : CommonNeighbor R y z) : (frontTag R y z x).arc=(y,x.val) :=
  neighborTag_arc _ _ _ _

theorem backArc (x : CommonNeighbor R y z) : (backTag R y z x).arc=(x.val,z) :=
  neighborTag_arc _ _ _ _

theorem frontMem (x : CommonNeighbor R y z) : (frontTag R y z x).1∈R.edges :=
  incident_tag_edge (neighborTag_mem _ _ _ _)

theorem backMem (x : CommonNeighbor R y z) : (backTag R y z x).1∈R.edges :=
  incident_tag_edge (neighborTag_mem _ _ _ _)

theorem mid_ne_front (x : CommonNeighbor R y z) : x.val≠y :=
  fun h => Graph.adj_ne (retained_neighbor_mem.mp x.property).1 h.symm

theorem mid_ne_back (x : CommonNeighbor R y z) : x.val≠z :=
  fun h => Graph.adj_ne (retained_neighbor_mem.mp x.property).2 h.symm

theorem paths_separate (ne : y≠z) (x u : CommonNeighbor R y z) :
    ((frontTag R y z x).1=(frontTag R y z u).1 → x=u) ∧
    ((backTag R y z x).1=(backTag R y z u).1 → x=u) ∧
    (frontTag R y z x).1≠(backTag R y z u).1 := by
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases tags_same_physical h with h|h <;> rw [frontArc,frontArc] at h
    · exact Subtype.ext (congrArg Prod.snd h)
    · exact False.elim (mid_ne_front R y z u (congrArg Prod.fst h).symm)
  · intro h
    rcases tags_same_physical h with h|h <;> rw [backArc,backArc] at h
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact False.elim (mid_ne_back R y z x (congrArg Prod.fst h))
  · intro h
    rcases tags_same_physical h with h|h <;> rw [frontArc,backArc] at h
    · exact mid_ne_front R y z u (congrArg Prod.fst h).symm
    · exact ne (congrArg Prod.fst h)

noncomputable def pathTerm (g : Nat) (x : CommonNeighbor R y z) : TestTerm (Address v g) :=
  ⟨[(.inl (frontTag R y z x).1,(frontTag R y z x).2),(.inl (backTag R y z x).1,(backTag R y z x).2)],
    (v:Rat)⁻¹,by exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)))⟩

noncomputable def pathTest (g : Nat) : List (TestTerm (Address v g)) :=
  (retainedNeighbors R y z).attach.map (pathTerm R y z g)

private theorem attach_nodup {α : Type} {S : List α} (nd : S.Nodup) : S.attach.Nodup := by
  have e : (S.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  exact List.Pairwise.of_map Subtype.val (fun _ _ ne h => ne (congrArg Subtype.val h)) e

theorem path_exposure (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ne : y≠z) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) 3 (score (pathTest R y z g))) := by
  have iso b : (((pathTest R y z g).filter (fun t => t.inspects b)).length)≤1 := by
    unfold pathTest
    rw [List.filter_map,List.length_map]
    have nd := (List.nodup_finRange v).filter (fun t => decide ((incidentTags R y).any
      (fun e => e.arc.2==t) = true ∧ (incidentTags R z).any (fun e => e.arc.2==t) = true))
    have nd' : (retainedNeighbors R y z).Nodup := nd
    apply singleton_count_by_unique _ (attach_nodup nd')
    intro x u hx hu b₀ b₁
    have h (t : CommonNeighbor R y z)
        (hb : (pathTerm R y z g t).inspects b=true) :
        b=Sum.inl (frontTag R y z t).1 ∨ b=Sum.inl (backTag R y z t).1 := by
      have e := TestTerm.inspects_iff.mp hb
      simpa only [pathTerm,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] using e
    have h' := paths_separate R y z ne x u
    rcases h x b₀ with e|e <;> rcases h u b₁ with f|f
    · exact h'.1 (Sum.inl.inj (e.symm.trans f))
    · exact False.elim (h'.2.2 (Sum.inl.inj (e.symm.trans f)))
    · exact False.elim ((paths_separate R y z ne u x).2.2 (Sum.inl.inj (f.symm.trans e)))
    · exact h'.2.1 (Sum.inl.inj (e.symm.trans f))
  have size : (pathTest R y z g).length≤v := by
    rw [pathTest,List.length_map,List.length_attach,retainedNeighbors]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)
  have out := isolated_exposure_bound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
    v 2 1 1 (Nat.zero_lt_of_lt y.isLt) (by decide) (allAddr_nd R g) (native_law_valid L d0 d1 η1)
    (pathTest R y z g) (by simpa only [Nat.one_mul] using size)
    (fun t ht => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      simp [pathTerm,Rat.div_def]) (fun b _ => iso b)
  simpa only [Rat.natCast_ofNat,Rat.mul_one,show (1:Rat)+2=3 by grind] using out

theorem path_test_exact (ω : Address v g→Bool) :
    score (pathTest R y z g) ω=
      ((Orientation.candidates (sampleArcs R ω) (y,z)).length:Rat)/(v:Rat) := by
  let A := sampleArcs R ω
  let U := (retainedNeighbors R y z).attach
  let p (x : CommonNeighbor R y z) := takes (pathTerm R y z g x).bits ω
  have actual (x : CommonNeighbor R y z) :
      p x=true ↔ (y,x.val)∈A ∧ (x.val,z)∈A := by
    have front := tag_sample_membership R ω (frontTag R y z x) (frontMem R y z x)
    have back := tag_sample_membership R ω (backTag R y z x) (backMem R y z x)
    rw [frontArc] at front
    rw [backArc] at back
    change _ ↔ (y,x.val)∈sampleArcs R ω ∧ (x.val,z)∈sampleArcs R ω
    rw [front,back]
    have valid (a b : Bool) : validBit (some b) a=true ↔ a=b := by cases a <;> cases b <;> decide
    simp only [p,takes,pathTerm,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,valid]
  have samples (u x : Fin v) (h : (u,x)∈A) : R.Adj u x := by
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    refine ⟨e,he,?_⟩
    cases c : ω (.inl e)
    · right
      change directed e (ω (.inl e))=(u,x) at eq
      rw [c] at eq
      exact ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    · left
      change directed e (ω (.inl e))=(u,x) at eq
      rw [c] at eq
      exact ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  have E : ((U.filter p).map Subtype.val).Perm (Orientation.candidates A (y,z)) := by
    have n : (Orientation.candidates A (y,z)).Nodup := (List.nodup_finRange _).filter _
    have nd : (retainedNeighbors R y z).Nodup := (List.nodup_finRange _).filter _
    apply (List.perm_ext_iff_of_nodup (nodup_key_of_injective_on _ _ ((attach_nodup nd).filter _)
      (fun _ _ eq => Subtype.ext eq)) n).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact Orientation.mem_candidates.mpr ((actual t).mp (List.mem_filter.mp ht).2)
    · intro hx
      obtain ⟨f,b⟩ := Orientation.mem_candidates.mp hx
      have hm := retained_neighbor_mem.mpr ⟨samples y x f,Graph.adj_symm R (samples x z b)⟩
      let t : CommonNeighbor R y z := ⟨x,hm⟩
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_attach _ _,(actual t).mpr ⟨f,b⟩⟩,rfl⟩
  have len := E.length_eq
  rw [List.length_map] at len
  unfold score pathTest
  rw [List.map_map]
  change (U.map (fun x => ((v:Rat)⁻¹)*indicator (p x))).sum=_
  have step : (fun x : CommonNeighbor R y z => ((v:Rat)⁻¹)*indicator (p x))=
      fun x => if p x then (v:Rat)⁻¹ else 0 := by
    funext x
    cases p x <;> simp [indicator]
  rw [step,←sum_filter_as_ite,rat_sum_const,len]
  rfl

theorem path_term_mean (L : NativeBinary R Q allow a d η) (d0 : 0<d) (η1 : η≤1)
    (ne : y≠z) (x : CommonNeighbor R y z) :
    d*d*d*d/4/(v:Rat)≤expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (pathTerm R y z g x).score := by
  let F := frontTag R y z x
  let B := backTag R y z x
  let u := nativeReserve d
  let l := (d*d/2)
  let f := prescribedWeight (nativeEdgeProb a F.1) (some F.2)
  let b := prescribedWeight (nativeEdgeProb a B.1) (some B.2)
  have eq : expectation (law (nativeEdgeProb a) u) (allAddresses R g)
      (pathTerm R y z g x).score = ((v:Rat)⁻¹)*(f*b) := by
    change expectation (law (nativeEdgeProb a) u) (allAddresses R g) (fun (ω : Address v g→Bool) =>
      (v:Rat)⁻¹*indicator (takes [(Sum.inl F.1,F.2),(Sum.inl B.1,B.2)] ω))=_
    rw [exp_scale,two_path_mean _ _ _ (allAddr_nd R g) _ _ (paths_separate R y z ne x x).2.2
      _ _ (allAddr_edge (frontMem R y z x)) (allAddr_edge (backMem R y z x))]
  -- The direction-probability formula is independent of guest. A
  -- real residual edge plus d>0 ensures some eligible guest exists.
  have g0 : 0<g := by
    have m := L.legal_guests F (frontMem R y z x)
    have nz := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
    have p := Rat.mul_pos d0 nz
    have len := Nat.le_trans (List.length_filter_le
      (eligible Q allow F) (List.finRange g)) (show (List.finRange g).length≤g by simp)
    have gNon := Rat.natCast_le_natCast.mpr len
    have pos : 0<(g:Rat) := by unfold guestsAt at m; grind
    exact Rat.natCast_pos.mp pos
  let i : Fin g := ⟨0,g0⟩
  have low := (native_probability_bounds L d0 η1 (t := F) (frontMem R y z x) i).1
  have lob := (native_probability_bounds L d0 η1 (t := B) (backMem R y z x) i).1
  have l0 : 0≤l := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt d0) (Rat.le_of_lt d0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  have f0 : 0≤f := Rat.le_trans l0 low
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)))
  have h : (v:Rat)⁻¹*(l*l)≤(v:Rat)⁻¹*(f*b) := Rat.mul_le_mul_of_nonneg_left (rat_mul_le_pair low lob l0 f0) inv
  rw [eq]
  have E : d*d*d*d/4/(v:Rat)=(v:Rat)⁻¹*(l*l) := by
    dsimp [l]
    simp only [Rat.div_def]
    grind
  rwa [E]

theorem path_test_lower (L : NativeBinary R Q allow a d η) (d0 : 0<d) (η1 : η≤1) (ne : y≠z) :
    d*d*d*d*d/4≤expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (score (pathTest R y z g)) := by
  let J := (retainedNeighbors R y z).attach
  let b := d*d*d*d/4/(v:Rat)
  have eq : expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (score (pathTest R y z g)) = (J.map fun x =>
        expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
          (pathTerm R y z g x).score).sum := by
    unfold score pathTest
    rw [expectation_sum,List.map_map]
    rfl
  rw [eq]
  have lower := rat_sum_map_le J (fun _ => b) _ (fun x _ => path_term_mean R y z L d0 η1 ne x)
  rw [rat_sum_const,List.length_attach] at lower
  have d0' := Rat.le_of_lt d0
  have vb := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have b0 : 0≤b := Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg d0' d0') d0') d0')
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))) (Rat.le_of_lt (Rat.inv_pos.mpr vb))
  have g := Rat.mul_le_mul_of_nonneg_right (L.two_paths y z ne) b0
  have cancel := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vb)
  have E : d*(v:Rat)*b=d*d*d*d*d/4 := by
    dsimp [b]
    simp only [Rat.div_def]
    grind
  rw [E] at g
  exact Rat.le_trans g lower

end BHPT.TerminalMoments
