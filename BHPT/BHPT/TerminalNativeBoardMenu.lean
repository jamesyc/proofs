module
public import BHPT.TerminalNativeTipBook
public import BHPT.AtomDecompXsplit
public import BHPT.AtomBulkFinishRegister
public import BHPT.AtomTupleCounting

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Nibble Coins
variable {g K v w N : Nat} {F : Family g} {D : AtomDecomposition F K} (R : D.Expansion)

theorem prior_labels_small {L : Fin g→Nat} (cost : D.Costed w N L)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (a : Fin D.jobs.length) :
    (R.prior label a).length≤2 := by
  unfold prior contact
  rw [List.length_map]
  exact R.roster_cost cost _ .primary [.direct] a

private def shortLabels (v : Nat) : List (Trace v) :=
  labelTuples v 0 ++ labelTuples v 1 ++ labelTuples v 2

private theorem mem_shortLabels {u : Trace v} (h : u.length≤2) : u∈shortLabels v := by
  have m := label_tuple_complete u
  have l : u.length=0 ∨ u.length=1 ∨ u.length=2 := by omega
  unfold shortLabels
  rcases l with p|p|p <;> rw [p] at m
  · exact List.mem_append_left _ (List.mem_append_left _ m)
  · exact List.mem_append_left _ (List.mem_append_right _ m)
  · exact List.mem_append_right _ m

private theorem shortLabels_count (v : Nat) (v2 : 2≤v) :
    (shortLabels v).length≤v^3 := by
  simp only [shortLabels,List.length_append,label_tuple_count,Nat.pow_zero,Nat.pow_one]
  have p : 2*v≤v^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right v v2
  have q : 2*v^2≤v^3 := by
    have h := Nat.mul_le_mul_left (v^2) v2
    rwa [←Nat.pow_succ,Nat.mul_comm (v^2) 2] at h
  omega

noncomputable def nativeBoardFixed (label : (i : Fin g)→Fin (F i).order→Fin v) (a : Fin D.jobs.length) : Trace v :=
  ((R.origin a).sorted.fixed.map (label (D.job a).1))

/-- Only the attached physical labels and the earlier neighbors of
the primary vary after the draw. The source atom and orientation
are fixed once for each original job. -/
structure NativeBoardKey (D : AtomDecomposition F K) (v : Nat) where
  job : Fin D.jobs.length
  fixed : Trace v
  prior : Trace v
  reserve : Bool

noncomputable def nativeBoardWords (D : AtomDecomposition F K) (v : Nat) (a : Fin D.jobs.length) : List (NativeBoardKey D v) :=
  (labelTuples v (D.job a).2.fixed.length).flatMap fun x =>
    (shortLabels v).flatMap fun p => [⟨a,x,p,false⟩,⟨a,x,p,true⟩]

noncomputable def nativeBoardKeys (D : AtomDecomposition F K) (v : Nat) : List (NativeBoardKey D v) :=
  (List.finRange D.jobs.length).flatMap (nativeBoardWords D v)

theorem native_board_registered {L : Fin g→Nat} (cost : D.Costed w N L)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (a : Fin D.jobs.length) (aux : Bool) :
    ⟨a,R.nativeBoardFixed label a,R.prior label a,aux⟩∈nativeBoardKeys D v := by
  have len : (R.nativeBoardFixed label a).length=(D.job a).2.fixed.length := by
    unfold nativeBoardFixed
    rw [List.length_map]
    rfl
  have h := label_tuple_complete (R.nativeBoardFixed label a)
  rw [len] at h
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨_,h,List.mem_flatMap.mpr ⟨_,mem_shortLabels (R.prior_labels_small cost label a),by cases aux <;> simp⟩⟩⟩

theorem native_board_count (v2 : 2≤v) (h : Nat) (jobs : D.jobs.length≤v^h) :
    (nativeBoardKeys D v).length≤v^(h+6) := by
  rw [Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ jobs)
  unfold nativeBoardKeys
  apply Nat.le_trans (m:=(List.finRange D.jobs.length).length*v^6) _ (Nat.le_of_eq (by simp))
  apply flatMap_length_bound
  intro a _
  unfold nativeBoardWords
  have sz : v^(D.job a).2.fixed.length≤v^2 :=
    Nat.pow_le_pow_right (by omega) (D.job a).2.boundary
  have a₁ : (shortLabels v).length*2≤v^4 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (shortLabels_count v v2) v2
  have b₁ (x : Trace v) : ((shortLabels v).flatMap fun p =>
      [⟨a,x,p,false⟩,⟨a,x,p,true⟩] : List (NativeBoardKey D v)).length≤v^4 :=
    Nat.le_trans (flatMap_length_bound _ _ 2 (by intro; simp)) a₁
  rw [show 6=2+4 by decide,Nat.pow_add]
  apply Nat.le_trans (flatMap_length_bound _ _ _ (fun x _ => b₁ x))
  rw [label_tuple_count]
  exact Nat.mul_le_mul_right _ sz



variable {U : AtomDecomposition F K} {X : U.Scaffold v} {n : Nat}
variable {C : SColorScale} {B : NativeBank v g}
variable {R} {J : TipBook R X n} (T : TipBook.Tape J B C)
variable (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
variable (A : SparsePalette v g) (r : Nat)

noncomputable def boardLabel (e : NativeBoardKey D v) (u : Fin (F (D.job e.job).1).order) :
    Fin v :=
  e.fixed.getD ((R.origin e.job).sorted.fixed.idxOf u) ⟨0,J.v0⟩

noncomputable def boardShape (e : NativeBoardKey D v) : AtomTemplate v g :=
  (R.origin e.job).sorted.template (D.job e.job).1 (boardLabel (J:=J) e) (fun _ => true) (fun _ => true)

noncomputable def boardPalette (e : NativeBoardKey D v) : SparsePalette v g :=
  A.withEarlier X.hub r e.prior

def BoardAdmissible (e : NativeBoardKey D v) : Prop :=
  (∀ i k,(boardShape (J:=J) e).anchor i=(boardShape (J:=J) e).anchor k→i=k) ∧
  spread (rosterHome X.hub) r (bulkBase (boardShape (J:=J) e))

noncomputable def boardLocal (e : NativeBoardKey D v) (good : BoardAdmissible (J:=J) r e) :
    BulkLocal (boardShape (J:=J) e) (T.colors.bulkPaint t scale protect)
      SColorScale.ink (rosterHome X.hub) r J.seat.p C.jointFloor where
  root := (R.origin e.job).rooted _ _ _ _
  source := J.seat.law e.job
  trials := J.seat.trials e.job
  positive := (R.origin e.job).sorted.positive
  incident := (R.origin e.job).sorted.template_free_incident _ _ _ _
  injective := good.1
  ground := (boardPalette (X:=X) A r e).ground X.hub r
  rate := C.joint_floor.1
  supply := T.colors.ink_supply t scale protect _

noncomputable def boardEntry (e : {e : NativeBoardKey D v // BoardAdmissible (J:=J) r e}) :
    MenuItem (T.colors.bulkPaint t scale protect) :=
  ((boardLocal T t scale protect A r e.val e.property).book e.val.reserve).item

open scoped Classical in
noncomputable def boardKeys : List {e : NativeBoardKey D v // BoardAdmissible (J:=J) r e} :=
  ((nativeBoardKeys D v).attach.filter fun e => decide (BoardAdmissible (J:=J) r e.val)).attach.map
    fun e => ⟨e.val.val, by
      have h := (List.mem_filter (p:=fun (x : {a // a∈nativeBoardKeys D v}) => decide (BoardAdmissible (J:=J) r x.val))).mp e.property
      exact of_decide_eq_true h.2⟩

theorem board_keys_mem (e : {e : NativeBoardKey D v // BoardAdmissible (J:=J) r e})
    (h : e.val∈nativeBoardKeys D v) : e∈boardKeys (J:=J) r := by
  classical
  let u : {a // a∈nativeBoardKeys D v} := ⟨e.val,h⟩
  have k : u∈((nativeBoardKeys D v).attach.filter fun x => decide (BoardAdmissible (J:=J) r x.val)) :=
    List.mem_filter.mpr ⟨List.mem_attach _ u,decide_eq_true e.property⟩
  exact List.mem_map.mpr ⟨⟨u,k⟩,List.mem_attach _ _,Subtype.ext rfl⟩

theorem board_keys_count (h : Nat) (v2 : 2≤v) (jobs : D.jobs.length≤v^h) :
    (boardKeys (J:=J) r).length≤v^(h+6) := by
  classical
  unfold boardKeys
  rw [List.length_map,List.length_attach]
  exact Nat.le_trans (List.length_filter_le _ _)
    (by rw [List.length_attach]; exact native_board_count v2 h jobs)

theorem key_prior_small {e : NativeBoardKey D v} (mem : e∈nativeBoardKeys D v) :
    e.prior.length≤2 := by
  unfold nativeBoardKeys nativeBoardWords at mem
  obtain ⟨a,_,q⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,_,q⟩ := List.mem_flatMap.mp q
  obtain ⟨s,ms,q⟩ := List.mem_flatMap.mp q
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at q
  rcases q with rfl|rfl <;> change s.length≤2 <;>
    rcases List.mem_append.mp ms with m|m
  · rcases List.mem_append.mp m with p|p <;> have h := label_tuple_length p <;> omega
  · have h := label_tuple_length m; omega
  · rcases List.mem_append.mp m with p|p <;> have h := label_tuple_length p <;> omega
  · have h := label_tuple_length m; omega

theorem board_key_original {e : {e : NativeBoardKey D v // BoardAdmissible (J:=J) r e}}
    (m : e∈boardKeys (J:=J) r) : e.val∈nativeBoardKeys D v := by
  classical
  unfold boardKeys at m
  obtain ⟨u,_,e⟩ := List.mem_map.mp m
  exact (congrArg Subtype.val e) ▸ u.val.property

/-- The pre-draw registration is evaluated using the literal seat
laws, precommitted palette, and bounded original job labels. -/
noncomputable def publicBoard (d b : Nat) (α : Rat) (α1 : 1≤α)
    (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤d)
    (thin : ∀ x,(A.forbidden x).length≤b) :
    PublicBulk (T.colors.bulkPaint t scale protect) K d (b+2*(d+1)^r) r α C.jointFloor := by
  classical
  let L := (boardKeys (J:=J) r).map (boardEntry T t scale protect A r)
  let P (u : MenuItem (T.colors.bulkPaint t scale protect)) (h : u∈L) :=
    Classical.choose (List.mem_map.mp h)
  have Pvalid (u) (h : u∈L) := Classical.choose_spec (List.mem_map.mp h)
  have q : C.jointFloor≤1 := by
    have a := C.joint_floor.2.2.1
    have e := C.vacancySlot
    have k := C.slotRoom
    have m := J.margin
    have n := J.b1
    let x : Fin v := ⟨0,J.v0⟩
    have δ := (T.colors.remainderRoom x x).1
    have δ1 := (T.colors.remainderRoom x x).2
    have leaf := C.leaf_le
    have stock := C.stock_le
    have term := C.term0
    have f := C.joint_floor.2.1
    have ε1 : C.ε≤1 := by have p := C.ε0; grind
    have δ0 := C.δ0
    exact Rat.le_trans f
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ε1 (Rat.le_of_lt δ0)) (by grind))
  refine ⟨L,X.hub,(fun u=>if h:u∈L then boardPalette (X:=X) A r (P u h).val else A),
    cap,?_,?_,?_,?_,?_,C.joint_floor.1,q⟩
  · intro u h a
    rw [dite_eq_left h]
    exact A.earlier_budget X.hub r _ (key_prior_small (board_key_original r (Pvalid u h).1)) cap thin a
  · intro u h
    rw [←(Pvalid u h).2]
    exact (P u h).property.2
  · intro u h
    rw [dite_eq_left h]
    let j := P u h
    have eq : boardEntry T t scale protect A r j=u := (Pvalid u h).2
    have aux (a : MenuItem (T.colors.bulkPaint t scale protect))
        (e : boardEntry T t scale protect A r j=a) :
        a.2.Static (((boardPalette (X:=X) A r j.val).ground X.hub r).exclusions a.1) := by
      subst a
      exact (boardLocal T t scale protect A r j.val j.property).fence _
    exact aux u eq
  · intro u h
    rw [←(Pvalid u h).2]
    exact (boardLocal T t scale protect A r (P u h).val (P u h).property).calibration _ α1 rate
      ((R.origin (P u h).val.job).sorted.small)
  · intro u h
    rw [←(Pvalid u h).2]
    exact (D.job (P u h).val.job).2.boundary


theorem public_board_registered (d b : Nat) (α : Rat) (α1 : 1≤α)
    (rate : (v:Rat)*J.seat.p≤α) (cap : ∀ x,(rosterIncidence X.hub x).length≤d)
    (thin : ∀ x,(A.forbidden x).length≤b)
    (e : NativeBoardKey D v) (mem : e∈nativeBoardKeys D v)
    (good : BoardAdmissible (J:=J) r e) :
    boardEntry T t scale protect A r ⟨e,good⟩∈(publicBoard T t scale protect A r d b α α1 rate cap thin).jobs :=
  List.mem_map_of_mem (board_keys_mem r ⟨e,good⟩ mem)

theorem public_board_count (d b : Nat) (α : Rat) (α1 : 1≤α)
    (rate : (v:Rat)*J.seat.p≤α) (cap : ∀ x,(rosterIncidence X.hub x).length≤d)
    (thin : ∀ x,(A.forbidden x).length≤b) (h : Nat) (v2 : 2≤v) (jobs : D.jobs.length≤v^h) :
    (catalogueOf (publicBoard T t scale protect A r d b α α1 rate cap thin).jobs).length≤v^((h+6)+(3*K+1)) := by
  apply (publicBoard T t scale protect A r d b α α1 rate cap thin).count v2
  change ((boardKeys (J:=J) r).map _).length≤v^(h+6)
  rw [List.length_map]
  exact board_keys_count r h v2 jobs

/-- Reconstruct the exact later fixed labels, not just an
isomorphic template. Operational permissions are left to activation. -/
theorem board_shape_recovers (label : (i : Fin g)→Fin (F i).order→Fin v)
    (a : Fin D.jobs.length) (aux : Bool)
    (slots : Fin g→Fin v→Bool) (edges : Edge v→Bool) :
    boardShape (J:=J) ⟨a,R.nativeBoardFixed label a,R.prior label a,aux⟩ =
      beforeActivation (R.table label slots edges a) := by
  let O := (R.origin a).sorted
  have recover : ∀ k : Fin O.fixed.length,
      boardLabel (J:=J) ⟨a,R.nativeBoardFixed label a,R.prior label a,aux⟩ (O.fixed.get k) =
        label (D.job a).1 (O.fixed.get k) := by
    intro k
    change ((O.fixed.map (label (D.job a).1)).getD
      (O.fixed.idxOf (O.fixed.get k)) ⟨0,J.v0⟩)=_
    simp only [List.get_eq_getElem]
    rw [O.fixedDistinct.idxOf_getElem _ k.isLt,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem k.isLt]
    rfl
  unfold boardShape Expansion.table beforeActivation OriginalAtom.template atomTemplateOfTree
  have q : (fun k : Fin O.fixed.length =>
      boardLabel (J:=J) ⟨a,R.nativeBoardFixed label a,R.prior label a,aux⟩ (O.fixed.get k)) =
      (fun k : Fin O.fixed.length => label (D.job a).1 (O.fixed.get k)) := funext recover
  rw [q]


/-- One actual free source vertex per job bounds the job inventory;
cropping and reordered labels cannot enlarge this source count. -/
theorem native_jobs_order (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    (hosts : g≤2*v) (v2 : 2≤v) : D.jobs.length≤v^3 := by
  let first (a : Fin D.jobs.length) : D.Cell := ⟨a,⟨0,(D.job a).2.positive⟩⟩
  let V : List (Site F) := (List.finRange g).flatMap fun i =>
    (List.finRange (F i).order).map (Sigma.mk i)
  have inj {a b : Fin D.jobs.length} (e : D.cell (first a)=D.cell (first b)) : a=b :=
    congrArg Sigma.fst (D.cell_injective fresh e)
  have ds : ((List.finRange D.jobs.length).map fun a => D.cell (first a)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e => ne (inj e)))
  have sub : ((List.finRange D.jobs.length).map fun a => D.cell (first a))⊆V := by
    intro x m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩
  have sz := ds.length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at sz
  have b : V.length≤g*v := by
    unfold V
    apply Nat.le_trans (flatMap_length_bound _ _ v (fun i _ => by
      rw [List.length_map,List.length_finRange]; exact within i))
    simp only [List.length_finRange,Nat.le_refl]
  have exp : 2*v*v≤v^3 := by
    have p := Nat.mul_le_mul_right (v*v) v2
    rw [show v^3=v*v*v by simp [Nat.pow_succ]]
    simpa only [←Nat.mul_assoc] using p
  exact Nat.le_trans sz (Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right v hosts) exp))

end BHPT.AtomPrep.AtomDecomposition.Expansion
