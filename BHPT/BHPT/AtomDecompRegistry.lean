module
public import BHPT.AtomDecompOpenEdges

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Binary Nibble PathCase
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (C : D.Trim)
variable (I : D.Installed v) (P : PaidOrdinaryAtoms (C.templates I))

theorem local_live (a : Fin C.body.jobs.length)
    (t : Fin ((C.templates I a).free+(C.templates I a).fixed)) :
    ¬(C.cuts (C.body.job a).1).out ((C.body.job a).2.embed.toFun t) := by
  refine Fin.addCases ?_ ?_ t
  · intro u
    erw [(C.body.job a).2.free_at]
    exact ((C.cuts _).live (C.body.job_mem a) ((C.body.job a).2.free.get_mem u)).2
  · intro u
    erw [(C.body.job a).2.fixed_at]
    exact fun z => (C.cuts _).safe _ z
      ((C.cuts _).fixed (C.body.job_mem a) ((C.body.job a).2.fixed.get_mem u))

theorem source_active {a} {f} (m : f∈(C.templates I a).graph.edges) :
    C.Alive (C.source I a f) := by
  refine ⟨Leaf.occurs_iff.mpr ((C.body.job a).2.original m),?_⟩
  have l := C.local_live I a f.low
  have r := C.local_live I a f.high
  change ¬(C.cuts (C.body.job a).1).out (Edge.map (C.body.job a).2.embed f).low ∧
      ¬(C.cuts (C.body.job a).1).out (Edge.map (C.body.job a).2.embed f).high
  unfold Edge.map Edge.ofDistinct
  split
  · exact ⟨l,r⟩
  · exact ⟨r,l⟩

theorem prior_active {o} (h : D.Prior o) : C.Alive o :=
  ⟨h.1,fun z => (C.cuts _).safe _ z h.2.1,fun z => (C.cuts _).safe _ z h.2.2⟩

theorem chosen {a : Fin C.body.jobs.length} {R : AtomRealization (C.templates I a)}
    (m : (⟨a,R⟩ : AtomChoice (C.templates I))∈P.choices) : R=P.pick a := by
  have d := P.allJobs.nodup_iff.mpr (List.nodup_finRange _)
  have e := Binary.eq_of_nodup_key P.choices Sigma.fst d m (P.pick_mem a) rfl
  exact eq_of_heq (Sigma.mk.inj e).2

theorem pre_used {e} (m : e∈I.receipts.map AtomPriorReceipt.paid) :
    ∃ o,C.Alive o ∧ e.val=name (C.image I P) o := by
  obtain ⟨r,rh,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp rh
  have prior := D.mem_prior.mp t.property
  exact ⟨t.val,C.prior_active prior,(I.receipt_exact t).trans (C.anchor_name I P prior).symm⟩

theorem row_used {e} (m : e∈P.choices.flatMap AtomChoice.edges) :
    ∃ o,C.Alive o ∧ e.val=name (C.image I P) o := by
  obtain ⟨⟨a,R⟩,ra,u⟩ := List.mem_flatMap.mp m
  have h := C.chosen I P ra
  subst R
  obtain ⟨f,k,rfl⟩ := List.mem_map.mp u
  exact ⟨_,C.source_active I k,(C.paid_name I P a f).symm⟩

/-- Literally the complement of *all and only* the assigned edges:
there are no parked host edges or virtual edges in the ledger. -/
theorem residual_exact (e : Edge v) : e∈(C.residual I P).edges ↔
    ∀ o,C.Alive o→e.val≠name (C.image I P) o := by
  constructor
  · exact fun r _ m eq => C.unused I P (C.untouched I P) m (List.mem_map.mpr ⟨_,r,eq⟩)
  intro h
  apply List.mem_filter.mpr
  refine ⟨Edge.mem_complete e,decide_eq_true ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨o,m,k⟩ := C.pre_used I P a
    exact h o m k
  · intro a
    obtain ⟨o,m,k⟩ := C.row_used I P a
    exact h o m k

end BHPT.AtomPrep.AtomDecomposition.Trim

namespace BHPT.AtomPrep.Decomp.Stage
open Binary Nibble PathCase
variable {g n K w l N : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}
    (S : Stage F K w l N) (C : Plans B)
    (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Clear (C i))
    (I : S.uncut.Installed (hostOrder n))
    (P : PaidOrdinaryAtoms ((S.trim C high ok).templates I))

noncomputable def exterior : Exterior C n :=
  (S.trim C high ok).exterior I P C (fun _ _ => Iff.rfl) ((S.trim C high ok).untouched I P)

theorem complement (e : Edge (hostOrder n)) :
    e∈(S.exterior C high ok I P).residual.edges ↔
      ∀ o∈exteriorOccurrences C,e.val≠exteriorName (S.exterior C high ok I P).image o := by
  let R := S.trim C high ok
  have agree : R.Agrees C := fun _ _ => Iff.rfl
  exact (R.residual_exact I P e).trans ⟨fun h o m => h o ((R.alive_iff C agree).mpr m),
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
      (S.exterior C high ok I P).image i (L.site 0)=R.value I P b ∧
      (S.exterior C high ok I P).image i (L.site (Fin.last ((C i).kind a).length))=R.value I P d := by
  let R := S.trim C high ok
  obtain ⟨A,Q,first,last,ne⟩ := S.endpoints C high ok i a
  obtain ⟨s,e,r,u⟩ := R.endpoint_cell first
  obtain ⟨t,f,z,v⟩ := R.endpoint_cell last
  exact ⟨⟨s,r⟩,⟨t,z⟩,(fun h => ne (eq_of_heq (Sigma.mk.inj
    (e.symm.trans ((congrArg R.body.job h).trans f))).2)),u,v,R.at_ordinary I P u,R.at_ordinary I P v⟩

theorem finish_path (rest : PaidCrops (S.exterior C high ok I P)) : Nonempty (Packing n F) :=
  rest.finish

end BHPT.AtomPrep.Decomp.Stage
