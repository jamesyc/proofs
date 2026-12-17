module
public import BHPT.AtomAnchorRunFromTape
public import BHPT.AtomBulkFinishGeometry
public import BHPT.AtomDecompLtable

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

def LinkFar (P : FamilyAnchorState D v O E) : Prop :=
  ∀ b, P.Act b → ¬Within (hubIncidence (rosterHome P.S.fixedHubs)) P.S.radius
    (.inl (P.label b.1 b.2.2)) (.inl (P.label b.1 b.2.1))

theorem link_far_at_start (P : FamilyAnchorState D v O E) (empty : ∀ i,(P.A i).1=0) : P.LinkFar := by
  intro b m
  have q := m.1
  rw [empty b.1,List.take_zero] at q
  exact False.elim (List.not_mem_nil q)

theorem link_far_advance (P : FamilyAnchorState D v O E) (good : D.Sound) (h : P.LinkFar)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.advance good i R).LinkFar := by
  intro b act
  change ¬Within (hubIncidence (rosterHome P.S.fixedHubs)) P.S.radius
    (.inl ((P.advance good i R).label b.1 b.2.2)) (.inl ((P.advance good i R).label b.1 b.2.1))
  rcases P.split_activated good i R act with old|⟨p,m,rfl⟩
  · have ac := P.allowed_act good old
    unfold label
    rw [P.previous_label good i b.1 R ac.1,P.previous_label good i b.1 R ac.2]
    exact h b old
  · change ¬Within (hubIncidence (rosterHome P.S.fixedHubs)) P.S.radius
      (.inl ((P.advance good i R).label i p)) (.inl ((P.advance good i R).label i ((D i).current (P.A i).1 hk)))
    unfold label
    rw [P.previous_label good i i R ((D i).all_earlier_placed (good i) _ hk m),P.next_label good i R]
    exact (AnchorGuardStock.rules R.allowed).2.2.1 _ ((P.A i).2.earlier_in_guard hk
      (List.mem_map.mpr ⟨p,m,rfl⟩))

namespace NativeAnchorRun

/-- No re-selection: every reached leaf of the real positive paid
anchor run retains separation of every activated source link. -/
theorem Reaches.link_far {p : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} (R : NativeAnchorRun good p A W) {hist : Trace v}
    (reach : R.Reaches Z hist) (start : A.cur.LinkFar) : Z.cur.LinkFar := by
  induction R generalizing hist with
  | finish B _ =>
    cases hist with
    | nil =>
      have eq : Z=B := reach
      exact eq.symm ▸ start
    | cons _ _ => exact False.elim reach
  | draw B i W hk row next ih =>
    cases hist with
    | nil => exact False.elim reach
    | cons y tail =>
      obtain ⟨pos,m⟩ := reach
      exact ih y pos m (B.cur.link_far_advance good start i (row.paid y pos).val)

end NativeAnchorRun

/-- The two endpoints of a real two-anchor job are an activated
bridge (not an arbitrary pair of old pins). That makes the old-new
and new-new cases identical on the same paid chronology. -/
theorem realized_fixed_pair (P : FamilyAnchorState D v O E)
    (good : D.Sound) (done : P.done) (far : P.LinkFar) (i : Fin g)
    {A : OriginalAtom (F i) K} (m : A∈(D i).atoms)
    {x y : Fin (F i).order} (hx : x∈A.fixed) (hy : y∈A.fixed) (xy : x≠y) :
    ¬Within (hubIncidence (rosterHome P.S.fixedHubs)) P.S.radius
      (.inl (P.label i x)) (.inl (P.label i y)) := by
  have whole : (D i).newOrder.take (P.A i).1=(D i).newOrder := by rw [done i,List.take_length]
  rcases AnchorTopology.bridge_side (good i) ⟨xy,A,m,hx,hy⟩ with ⟨xN,yB⟩|⟨yN,xB⟩
  · intro near
    exact far ⟨i,(x,y)⟩ ⟨by rw [whole]; exact xN,List.mem_append_right _ yB⟩
      (radius_reverse (hub_incidence_symm _) near)
  · exact far ⟨i,(y,x)⟩ ⟨by rw [whole]; exact yN,List.mem_append_right _ xB⟩

/-- The actual fixed letters and guest of each settled job satisfy
the pre-registered native-board geometry. The proof does not assume
a globally separated set of all old pins in one guest. -/
theorem settled_job_base (P : FamilyAnchorState D v O E) (good : D.Sound) (done : P.done)
    (guestFar : P.GuestFar) (linkFar : P.LinkFar) {r : Nat} (rad : r≤P.S.radius)
    (R : D.Expansion) (a : Fin D.jobs.length) (slots : Fin g→Fin v→Bool) (edges : Edge v→Bool) :
    let T := R.table P.label slots edges a
    (∀ k j,T.anchor k=T.anchor j→k=j) ∧
      spread (rosterHome P.S.fixedHubs) r (bulkBase T) := by
  let i := (D.job a).1
  let A := (D.job a).2
  have am : A∈(D i).atoms := D.job_mem a
  let T := R.table P.label slots edges a
  have anchors (k : Fin T.fixed) : T.anchor k=P.label i (A.fixed.get k) := rfl
  have guest : T.guest=i := rfl
  have live (k : Fin T.fixed) : A.fixed.get k∈(D i).placedIDs (P.A i).1 :=
    (P.full_placed done i).symm ▸ (good i).boundaryRole _ am _ (A.fixed.get_mem k)
  have gfar (k : Fin T.fixed) : ¬Within (hubIncidence (rosterHome P.S.fixedHubs)) r
      (.inr i) (.inl (T.anchor k)) := by
    rw [anchors]
    exact fun near => guestFar i _ (live k) (AnchorTopology.fixed_no_hub (good i) am (A.fixed.get_mem k))
      (radius_widen rad near)
  have afar (k j : Fin T.fixed) (ne : T.anchor k≠T.anchor j) :
      ¬Within (hubIncidence (rosterHome P.S.fixedHubs)) r
        (.inl (T.anchor k)) (.inl (T.anchor j)) := by
    simp only [anchors] at ne ⊢
    exact fun near => P.realized_fixed_pair good done linkFar i am (A.fixed.get_mem k) (A.fixed.get_mem j)
      (fun e => ne (congrArg (P.label i) e)) (radius_widen rad near)
  refine ⟨?_,?_⟩
  · intro k j e
    rw [anchors,anchors] at e
    exact Decomp.get_inj A.fixedDistinct ((P.A i).2.injection _ (live k) _ (live j) e)
  · intro x xm y ym ne near
    change x∈Sum.inr T.guest :: ((List.finRange T.fixed).map T.anchor).map Sum.inl at xm
    change y∈Sum.inr T.guest :: ((List.finRange T.fixed).map T.anchor).map Sum.inl at ym
    rcases List.mem_cons.mp xm with rfl|xm <;> rcases List.mem_cons.mp ym with rfl|ym
    · exact ne rfl
    · obtain ⟨_,w,rfl⟩ := List.mem_map.mp ym
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp w
      exact gfar j (by simpa only [guest] using near)
    · obtain ⟨_,w,rfl⟩ := List.mem_map.mp xm
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp w
      exact gfar k (radius_reverse (hub_incidence_symm _) (by simpa only [guest] using near))
    · obtain ⟨_,w,rfl⟩ := List.mem_map.mp xm
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp w
      obtain ⟨_,z,rfl⟩ := List.mem_map.mp ym
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp z
      exact afar k j (fun e => ne (congrArg Sum.inl e)) near

end BHPT.AtomPrep.FamilyAnchorState
