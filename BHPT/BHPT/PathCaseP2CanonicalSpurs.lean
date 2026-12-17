module
public import BHPT.PathCaseP2CanonicalCensus
public import BHPT.AtomBulkFinishSpurPeak

@[expose] public section

/-! Marked ordinary slots use the exact surviving collar vertices,
transported through the rooted order, with no new path endpoints. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge
variable {g K w l v c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))

variable (label : (i : Fin g)→Fin (W.family i).order→Fin v)
    (slots : Fin g→Fin v→Bool) (edges : Edge v→Bool)
    (a : Fin (S.trim C high ok).body.jobs.length)

noncomputable def pathSpurs : SpurChain (R.rooted label slots edges a) where
  marked t := if t0 : t<(R.table label slots edges a).free then
      S.flagged C high ok ⟨a,(R.origin a).down ⟨t,t0⟩⟩ else false
  outside t h := dite_eq_right (Nat.not_lt_of_ge h)
  parents t h := by
    let O := R.origin a
    have d : t+1<O.sorted.free.length := h
    obtain ⟨p,e,tp,equal⟩ := O.upward t d
    change (if m : O.parent t<O.sorted.free.length then
        S.flagged C high ok ⟨a,O.down ⟨O.parent t,m⟩⟩ else false)=false
    rw [←equal,dite_eq_left p.isLt]
    change S.flagged C high ok ⟨a,O.down p⟩=false
    by_cases pk : p.val+1=O.sorted.free.length
    · let z := O.sorted.number O.name
      have e : O.sorted.free.get z=O.name := O.sorted.get_number (O.same.mem_iff.mpr O.inside)
      have endz := O.origin_last e
      have pz : p=z := Fin.ext (by omega)
      have n : O.down p=( (S.trim C high ok).body.job a).2.number O.name := by
        unfold OriginalAtom.Origin.down
        rw [pz,e]
      rw [n]
      exact clean a
    · by_cases marked : S.flagged C high ok ⟨a,O.down p⟩=true
      · obtain ⟨u,_,_,uniq⟩ := S.leaf_cell C high ok a _ marked
        have p0 : p.val+1<O.sorted.free.length := by have j := p.isLt; omega
        obtain ⟨z,f,pz,_⟩ := O.upward p.val p0
        have downE := (O.up_adj (x:=O.down ⟨t,Nat.lt_of_succ_lt d⟩) (y:=O.down p)).mp (by
          simpa only [O.up_down] using e)
        have downF := (O.up_adj (x:=O.down p) (y:=O.down z)).mp (by simpa only [O.up_down] using f)
        have q := O.down_inj ((uniq _ (((S.trim C high ok).body.job a).2.localGraph.adj_symm downE)).trans
          (uniq _ downF).symm)
        have eq := congrArg Fin.val q
        change t=z.val at eq
        exact False.elim (by omega)
      · exact Bool.eq_false_iff.mpr marked
  primary _ t h := by
    let O := R.origin a
    change t+1=O.sorted.free.length at h
    have h0 : t<O.sorted.free.length := by omega
    change (if m : t<O.sorted.free.length then
      S.flagged C high ok ⟨a,O.down ⟨t,m⟩⟩ else false)=false
    rw [dite_eq_left h0]
    let z := O.sorted.number O.name
    have e : O.sorted.free.get z=O.name := O.sorted.get_number (O.same.mem_iff.mpr O.inside)
    have endz := O.origin_last e
    have tz : (⟨t,h0⟩ : Fin O.sorted.free.length)=z := by
      apply Fin.ext
      change t=z.val
      omega
    unfold OriginalAtom.Origin.down
    rw [tz,e]
    exact clean a

theorem path_spurs_flag (x : Fin (R.table label slots edges a).free) :
    (S.pathSpurs C high ok clean label slots edges a).marked x.val =
      S.flagged C high ok ⟨a,(R.origin a).down x⟩ := by
  exact dite_eq_left x.isLt

theorem path_spurs_nonport (t : Nat) (ht : (S.pathSpurs C high ok clean label slots edges a).marked t=true) :
    ¬(R.rooted label slots edges a).Special t := by
  rintro ⟨e,m,edgePort,edgeT,_⟩
  let O := R.origin a
  have e0 : O.sorted.free.length≤e.high.val := edgePort
  have e1 : e.high.val<O.sorted.free.length+((S.trim C high ok).body.job a).2.fixed.length := e.high.isLt
  let b : Fin ((S.trim C high ok).body.job a).2.fixed.length := ⟨e.high.val-O.sorted.free.length,by omega⟩
  have hb : e.high.val=O.sorted.free.length+b.val := by dsimp [b]; omega
  have el : e.low.val=(O.sorted.child b).val :=
    congrArg (fun q=>q.low.val) (O.sorted.edge_from_port b m hb)
  have q : (O.sorted.child b).val=t := el.symm.trans edgeT
  have flag := S.path_spurs_flag C high ok clean label slots edges a (O.sorted.child b)
  rw [q,ht] at flag
  have echild := congrArg O.down (O.up_child b)
  rw [O.down_up] at echild
  rw [←echild,S.nonport C high ok a b] at flag
  exact Bool.false_ne_true flag.symm

variable (B : BulkBoard R v c)

noncomputable def pathChanges : B.Changes := fun j =>
  (B.shape j).symm ▸ S.pathSpurs C high ok clean B.label B.slots B.edges j

private theorem marked_relabel {A : AtomTemplate v g} {s t : RootedBulk A}
    (eq : s=t) (U : SpurChain s) (i : Nat) :
    (eq ▸ U : SpurChain t).marked i=U.marked i := by cases eq; rfl

theorem pathChanges_canonical (j : Fin (S.trim C high ok).body.jobs.length) (x : Fin (B.job j).free) :
    B.tagged (S.pathChanges C high ok clean B) j x=
      S.flagged C high ok ⟨j,(R.origin j).down x⟩ := by
  unfold BulkBoard.tagged pathChanges
  rw [marked_relabel]
  exact S.path_spurs_flag C high ok clean B.label B.slots B.edges j x

theorem pathChanges_loose (j : Fin (S.trim C high ok).body.jobs.length) :
    (B.cell j).Loose (S.pathChanges C high ok clean B j) := by
  intro t ht
  change (S.pathChanges C high ok clean B j).marked t=true at ht
  unfold pathChanges at ht
  rw [marked_relabel] at ht
  rw [B.shape j]
  exact S.path_spurs_nonport C high ok clean B.label B.slots B.edges j t ht

theorem canonical_nominal (i : Fin g) :
    B.markedNominal (S.pathChanges C high ok clean B) i=((2*(C i).count:Nat):Rat) :=
  S.nominal_actual_tip_count C high ok B _ (S.pathChanges_canonical C high ok clean B) i

end BHPT.AtomPrep.Parity.Program
