module
public import BHPT.AtomDecompGprices

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Forced
open PathCase
variable {T : Tree} {K : Nat} (D : Forced T K) {B : BarePacking T} (C : CropPlan B)

/-- Crops are allowed only off parity rows. -/
def Allowed := D.base.Clear C ∧ (∀ _ : Fin C.count,D.seeds=[])

noncomputable def trimRow (high : 2≤D.hubCut) (h : D.Allowed C) :
    Erasure D.topology where
  root := D.root
  source := D.sound
  rooted := D.anchor_mem.mpr D.partition.root
  uncut := rfl
  out := C.cutInterior
  safe := by
    rintro _ ⟨a,p,_,_,rfl⟩
    rw [D.unchanged (h.2 a)]
    exact D.base.request_free C high h.1 a p

theorem ends (high : 2≤D.hubCut) (h : D.Allowed C) (a : Fin C.count) :
    ∃ A B, (D.trimRow C high h).EndSite ((C.request a).site 0) A ∧
      (D.trimRow C high h).EndSite ((C.request a).site (Fin.last (C.kind a).length)) B ∧
      A≠B := by
  have e := h.2 a
  cases D with
  | mk E s r b l p =>
    change E=[] at e
    subst E
    exact Plan.separated_endpoints ⟨r,b,l,p⟩ C high h.1 a

end BHPT.AtomPrep.Decomp.Forced

namespace BHPT.AtomPrep.Parity
open Decomp PathCase

variable {g n K w l N : Nat} {F : Family g} {W : Batch F}

def Row.seeds {T : Tree} (R : Row T) :=
  R.gone.map (fun x => R.number (R.parent x))

theorem Row.seed_bound {T : Tree} (R : Row T) : R.seeds.length≤2 := by
  rw [seeds,List.length_map]
  exact R.cap

structure Program (W : Batch F) (K w l N : Nat) where
  plans : (i : Fin g)→Forced (W.family i) K
  priced : ∀ i,(plans i).Priced w N l
  seeds : ∀ i,(plans i).seeds=(W.rows i).seeds

namespace Program

theorem make (h : NormalStock n F) (W : Batch F)
    (wpos : 0<w) (lpos : 0<l) (capacity : minAtomSize w l≤K)
    (big : anchorCutoff w K≤hostOrder n) : Nonempty (Program W K w l (hostOrder n)) := by
  have each := fun i => Forced.priced_plan (W.family i) (W.rows i).seeds
    (W.rows i).seed_bound ⟨0,(W.family i).nonempty⟩ K w (hostOrder n) l
    wpos lpos capacity big (W.orders h i)
  exact ⟨⟨fun i => Classical.choose (each i),
    fun i => (Classical.choose_spec (each i)).2.2,
    fun i => (Classical.choose_spec (each i)).1⟩⟩

variable (S : Program W K w l N)

noncomputable def D : AtomDecomposition W.family K := fun i => (S.plans i).topology

theorem sound : S.D.Sound := fun i => (S.plans i).sound

theorem cap : S.D.NonhubCap (topCut w K N) :=
  S.D.cap_of_cuts (fun i => (S.plans i).base) _ (fun i => (S.priced i).upper) (fun _ => rfl)

theorem meetings (i) : (S.D i).MeetingOlder := (S.plans i).meeting_older

theorem forced (i) (x) (a : x∈(W.rows i).gone) :
    (W.rows i).number ((W.rows i).parent x)∈(S.D i).skeleton := by
  apply (S.plans i).seeded
  rw [S.seeds]
  exact List.mem_map.mpr ⟨x,a,rfl⟩

theorem selected (P : (i : Fin g)→BarePacking (W.family i))
    (q : Fin g→Nat) (kind : (i : Fin g)→Fin (q i)→CropKind)
    {c : Nat} (big : 1944*c≤w) (pos : 0<c)
    (active : ∀ i,0<q i→i∈richRows N c (fun j => (P j).count) ∧ (W.rows i).gone=[])
    (small : ∀ i,3888*c*q i≤N) :
    ∃ C : Plans P,(∀ i,(S.plans i).Allowed (C i)) ∧
      ∀ i, ∃ e : (C i).count=q i, ∀ a,(C i).kind a=kind i (Fin.cast e a) := by
  have u (i) : q i≤(usableIds (P i) (S.plans i).base.barriers).length := by
    by_cases m : 0<q i
    · obtain ⟨rich,none⟩ := active i m
      have a : N≤1944*c*(P i).count := of_decide_eq_true (List.mem_filter.mp rich).2
      have enough := rich_remainder big pos a (S.priced i).excludedTips (small i)
      have same : (S.plans i).seeds=[] := by rw [S.seeds, Row.seeds, none];rfl
      rw [(S.plans i).unchanged same] at enough
      have actual := (S.plans i).base.available_runs (P i)
      omega
    · omega
  refine ⟨fun i => usablePlan (P i) (S.plans i).base.barriers (q i) (kind i) (u i),
    fun i => ⟨usablePlan_buffer _ _ _ _ _,?_⟩,fun _ => ⟨rfl,fun _ => rfl⟩⟩
  intro a
  have m : 0<q i := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  rw [S.seeds, Row.seeds, (active i m).2]
  rfl

variable {P : (i : Fin g)→BarePacking (W.family i)} (C : Plans P)
  (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))

include S ok in
theorem clear : W.Clear (C:=C) := by
  rintro i h _ ⟨a,_⟩
  have e := (ok i).2 a
  rw [S.seeds,Row.seeds,List.map_eq_nil_iff] at e
  exact h e

noncomputable def trim : S.D.Trim where
  cuts i := (S.plans i).trimRow (C i) (Nat.le_trans high (S.priced i).lower) (ok i)

theorem endpoints (i) (a : Fin (C i).count) :
    ∃ A B, ((S.trim C high ok).cuts i).EndSite (((C i).request a).site 0) A ∧
      ((S.trim C high ok).cuts i).EndSite
        (((C i).request a).site (Fin.last ((C i).kind a).length)) B ∧ A≠B :=
  (S.plans i).ends (C i) (Nat.le_trans high (S.priced i).lower) (ok i) a

variable (I : S.D.Installed (hostOrder n))
  (Q : PaidOrdinaryAtoms ((S.trim C high ok).templates I))
noncomputable def exterior : Exterior C n :=
  (S.trim C high ok).exterior I Q C (fun _ _ => Iff.rfl) ((S.trim C high ok).untouched I Q)

theorem complement (e : Edge (hostOrder n)) :
    e∈(S.exterior C high ok I Q).residual.edges ↔
      ∀ o∈exteriorOccurrences C,e.val≠exteriorName (S.exterior C high ok I Q).image o := by
  let R := S.trim C high ok
  have agree : R.Agrees C := fun _ _ => Iff.rfl
  exact (R.residual_exact I Q e).trans ⟨fun h o m => h o ((R.alive_iff C agree).mpr m),
    fun h o m => h o ((R.alive_iff C agree).mp m)⟩

/-- The probabilistic two-site argument can use the actual indexed
paid row of each endpoint. No claim that the two endpoint images
are independent is required here. -/
theorem endpoint_jobs (i : Fin g) (a : Fin (C i).count) :
    let R := S.trim C high ok
    let L := (C i).request a
    ∃ b d : R.body.Cell, b.1≠d.1 ∧
      R.body.cell b=⟨i,L.site 0⟩ ∧
      R.body.cell d=⟨i,L.site (Fin.last ((C i).kind a).length)⟩ ∧
      (S.exterior C high ok I Q).image i (L.site 0)=R.value I Q b ∧
      (S.exterior C high ok I Q).image i (L.site (Fin.last ((C i).kind a).length))=R.value I Q d := by
  let R := S.trim C high ok
  obtain ⟨A,Z,first,last,ne⟩ := S.endpoints C high ok i a
  obtain ⟨s,e,r,u⟩ := R.endpoint_cell first
  obtain ⟨t,f,z,v⟩ := R.endpoint_cell last
  exact ⟨⟨s,r⟩,⟨t,z⟩,(fun h => ne (eq_of_heq (Sigma.mk.inj
    (e.symm.trans ((congrArg R.body.job h).trans f))).2)),u,v,R.at_ordinary I Q u,R.at_ordinary I Q v⟩



theorem true_parent (i x) (h : x∈(W.rows i).gone) :
    (S.exterior C high ok I Q).image i ((W.rows i).number ((W.rows i).parent x)) =
    I.label i ((W.rows i).number ((W.rows i).parent x)) :=
  (S.trim C high ok).at_anchor I Q (List.mem_append_left _ (List.mem_append_left _ (S.forced i x h)))

theorem parent_cap (V : W.Ports (S.exterior C high ok I Q))
    (z : Fin (hostOrder n)) (owners : List (Fin g))
    (all : ∀ i p,p∈(S.D i).skeleton→I.label i p=z→i∈owners) :
    (W.roster (S.exterior C high ok I Q) V).parentCount z ≤ 2*owners.length := by
  apply W.parent_bound _ V z owners
  intro i x a paid
  rw [S.true_parent C high ok I Q i x a] at paid
  exact all i _ (S.forced i x a) paid

end Program
end BHPT.AtomPrep.Parity
