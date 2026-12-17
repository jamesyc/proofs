module
public import BHPT.PathCaseGGeometry
public import BHPT.PathChestMixed

@[expose] public section

/-! Transport guest-side masks, duties and cross degrees through the
actual active-index layout. The integer fourth-role bands and the
physical/mixed orientation inputs consume these exact observations. -/

namespace BHPT.PathCase.FStock
open Engine
variable {b j : Nat} {L : SideLayout b} (F : FStock L j)

def openFull (s : Bool) (g : Fin j) (x : Fin b) : Bool :=
  decide (named L s x ∉ F.forbidden g)

def requested (g : Fin j) (x : Fin b) : Bool :=
  decide ((g,x)∈F.pending)

theorem openFull_eq (s : Bool) (g : Fin j) (x : Fin b) :
    (if s then F.chest.freePlus g x else F.chest.freeMinus g x)=F.openFull s g x := by
  apply Bool.eq_iff_iff.mpr
  rw [F.free_iff,openFull,decide_eq_true_eq]

def pairedOpen (t : Triangle b) (g : Fin j) :=
  F.openFull false g t.x && F.openFull true g t.y

theorem ready_eq (t : Triangle b) (g : Fin j) : F.chest.ready t g=F.pairedOpen t g := by
  unfold Chest.ready pairedOpen
  rw [show F.chest.freeMinus g t.x=F.openFull false g t.x from F.openFull_eq false g t.x,
    show F.chest.freePlus g t.y=F.openFull true g t.y from F.openFull_eq true g t.y]

def guestCount (p : Fin j→Bool) : Nat :=
  (List.finRange j).countP p

theorem job_filter_eq (z : Fin b) (p : Fin j→Bool) :
    (F.chest.jobs z).countP (fun a => p a.1) = guestCount (fun g => F.requested g z && p g) := by
  unfold guestCount
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  let A := (F.chest.jobs z).filter (fun a => p a.1)
  let B := (List.finRange j).filter fun g => F.requested g z && p g
  have ndA : (A.map Prod.fst).Nodup :=
    Chest.col_index ((F.pending_unique.filter _).filter _) (fun _ c => (List.mem_filter.mp c).1)
  have ndB : B.Nodup := (List.nodup_finRange _).filter _
  have q : (A.map Prod.fst).Perm B := by
    apply (List.perm_ext_iff_of_nodup ndA ndB).mpr
    intro g
    unfold A B
    constructor
    · rintro a
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
      have h := List.mem_filter.mp hi
      obtain ⟨orig,he⟩ := (Chest.mem_jobs (C:=F.chest) (z:=z)).mp h.1
      have fit := h.2
      exact List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (he ▸ orig),fit⟩⟩
    · intro g0
      have k := Bool.and_eq_true_iff.mp (List.mem_filter.mp g0).2
      exact List.mem_map.mpr ⟨(g,z),List.mem_filter.mpr
        ⟨(Chest.mem_jobs (C:=F.chest) (z:=z)).mpr ⟨decide_eq_true_eq.mp k.1,rfl⟩,k.2⟩,rfl⟩
  have e := q.length_eq
  simpa only [A,B,List.length_map] using e

theorem duties_full (z : Fin b) :
    (F.chest.jobs z).length = guestCount (fun g => F.requested g z) := by
  have e := F.job_filter_eq z (fun _ => true)
  simpa using e

theorem triple_full (t : Triangle b) :
    (F.chest.jobs t.z).countP (F.chest.compat t) =
      guestCount (fun g => F.requested g t.z && F.pairedOpen t g) := by
  unfold Chest.compat
  simp only [F.ready_eq]
  exact F.job_filter_eq t.z (F.pairedOpen t)

theorem rowMask_eq (t : Triangle b) (g : Fin j) :
    F.chest.rowMask t g= (F.requested g t.z && F.pairedOpen t g) := by
  apply Bool.eq_iff_iff.mpr
  simp [Chest.rowMask,Chest.openSlot,requested,←F.ready_eq,Chest.ready,show F.chest.pending=F.pending from rfl]

theorem four_full (t : Triangle b) (z : Fin b) :
    F.chest.rowContact t z =
      guestCount (fun g => F.requested g z && (F.requested g t.z && F.pairedOpen t g)) := by
  unfold Chest.rowContact
  simp only [F.rowMask_eq]
  exact F.job_filter_eq z (fun g => F.requested g t.z && F.pairedOpen t g)

theorem two_full (t : Triangle b) :
    (List.finRange j).countP (F.chest.ready t) = guestCount (F.pairedOpen t) := by
  unfold guestCount
  congr 1
  funext g
  exact F.ready_eq t g

theorem joint_full (t r : Triangle b) :
    Rect.overlap F.chest.ready (List.finRange j) t r =
      guestCount (fun g => F.pairedOpen t g && F.pairedOpen r g) := by
  unfold Rect.overlap guestCount
  simp only [F.ready_eq]

private def testCross (F : FStock L j) (s : Bool) (x z : Fin b) : Prop :=
  if s then F.residual.Adj (L.left.toFun z) (L.right.toFun x) else
    F.residual.Adj (L.left.toFun x) (L.right.toFun z)

noncomputable def sideDegree (s : Bool) (x : Fin b) : Nat :=
  (List.finRange b).countP fun z => @decide _ (Classical.propDecidable (F.testCross s x z))

theorem incidence_full (s : Bool) (x : Fin b) : F.chest.incidence s x=F.sideDegree s x := by
  classical
  let key (u : Fin b × Fin b) := if s then u.2 else u.1
  let oth (u : Fin b × Fin b) := if s then u.1 else u.2
  let A := F.cross.filter fun p => key p == x
  let B := (List.finRange b).filter fun z => decide (F.testCross s x z)
  have ndA : (A.map oth).Nodup := by
    apply nodup_key (F.cross_unique.filter _)
    intro u hu w hw e
    have a := beq_iff_eq.mp (List.mem_filter.mp hu).2
    have c := beq_iff_eq.mp (List.mem_filter.mp hw).2
    cases s
    · exact Prod.ext (a.trans c.symm) e
    · exact Prod.ext e (a.trans c.symm)
  have ndB : B.Nodup := (List.nodup_finRange _).filter _
  have m : (A.map oth).Perm B := by
    apply (List.perm_ext_iff_of_nodup ndA ndB).mpr
    intro z
    unfold A B
    cases s <;> simp only [key,oth,Bool.false_eq_true,ite_false,ite_true,
      List.mem_map,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,decide_eq_true_eq,testCross,cross_adj]
    · refine ⟨?_,fun h => ⟨(x,z),⟨h,rfl⟩,rfl⟩⟩
      rintro ⟨⟨u,w⟩,⟨mem,rfl⟩,rfl⟩
      exact mem
    · refine ⟨?_,fun h => ⟨(z,x),⟨h,rfl⟩,rfl⟩⟩
      rintro ⟨⟨u,w⟩,⟨mem,rfl⟩,rfl⟩
      exact mem
  unfold Chest.incidence sideDegree
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  simpa only [A,B,List.length_map, key,chest] using m.length_eq

/-- Four guest-pattern frequencies from the actual F state, with
the physical cross degree and request column counted literally. -/
structure FullMaskCounts (u P Q r H : Nat) : Prop where
  hierarchy : Bounds u P Q b j r H
  duties : ∀ z, Band H (j*r) b (guestCount (fun g => F.requested g z))
  side : ∀ s z, Band H (j*r) b (F.sideDegree s z)
  triple : ∀ t : Triangle b, Band H (P*j*r) (Q*b)
    (guestCount (fun g => F.requested g t.z && F.pairedOpen t g))
  four : ∀ (t : Triangle b) z, z≠t.x → z≠t.y → z≠t.z →
    Band H (P*j*r*r) (Q*b*b)
      (guestCount (fun g => F.requested g z && (F.requested g t.z && F.pairedOpen t g)))
  two : ∀ t, Band H (P*j) Q (guestCount (F.pairedOpen t))
  disjoint : ∀ t w : Triangle b, w.x≠t.x → w.x≠t.y → w.y≠t.x → w.y≠t.y →
    Band H (P*P*j) (Q*Q)
      (guestCount (fun g => F.pairedOpen t g && F.pairedOpen w g))

theorem FullMaskCounts.project {u P Q r H : Nat} (h : FullMaskCounts F u P Q r H) :
    MaskCounts F.chest u P Q r H where
  hierarchy := h.hierarchy
  duties := fun z => by rw [F.duties_full]; exact h.duties z
  side := fun s z => by rw [F.incidence_full]; exact h.side s z
  triples := fun t => by rw [F.triple_full]; exact h.triple t
  four := fun t z h1 h2 h3 => by rw [F.four_full]; exact h.four t z h1 h2 h3
  simple := fun t => by rw [F.two_full]; exact h.two t
  disjoint := fun t w h1 h2 h3 h4 => by rw [F.joint_full]; exact h.disjoint t w h1 h2 h3 h4

/-- A common-neighbor pair uses the two actual same-side physical
labels on the full host; no adjacency across the paired halves is used. -/
noncomputable def sidePairCount (s : Bool) (x y : Fin b) : Nat :=
  (List.finRange b).countP fun z => @decide _ (Classical.propDecidable
    (F.residual.Adj (named L s x) (named L s z) ∧ F.residual.Adj (named L s y) (named L s z)))

theorem sidePair_full (s : Bool) (x y : Fin b) (ne : x≠y) :
    (SideProbe.path s x y ne).raw F.chest=F.sidePairCount s x y := by
  classical
  unfold SideProbe.raw sidePairCount
  apply congrArg (fun f => (List.finRange b).countP f)
  funext z
  apply Bool.eq_iff_iff.mpr
  simp [SideProbe.before,SideProbe.path,F.physical_iff]

theorem sidePairs_project (H r : Nat)
    (p : ∀ s x y, x≠y → Band H (2*(j*r)*(2*(j*r))*b) ((b*(b-1))*(b*(b-1)))
      (F.sidePairCount s x y)) :
    SidePairs F.chest H r := by
  intro s x y ne
  rw [F.sidePair_full]
  exact p s x y ne

theorem mixedLinks_full (p : Rat) (u : Engine.Role→Rat) (t : Nat)
    (h : ∀ g c B (_a : Engine.Admissible c B), B.length≤7 →
      let W := Engine.mixedWord g c B
      Near (F.fullCount W)
        (((2^(W.filterMap Literal.inspect).length:Nat):Rat)*(p^B.length*(u c*(b:Rat))))
        (((2*t:Nat):Rat)⁻¹*b)) :
    Engine.MixedLinks F.chest p u t := by
  intro g c B a hb
  unfold Engine.mixedProbe
  dsimp only
  rw [F.raw_full]
  exact h g c B a hb

end BHPT.PathCase.FStock
