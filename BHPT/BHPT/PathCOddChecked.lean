module
public import BHPT.PathCOddCatalogue

@[expose] public section

/-! Aggregate the physical odd reservation before running the greedy
sweep. One role roster supplies the graph bill; one common fixed-site
invoice supplies the host-cap budget. -/
namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge
variable {b m t : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {raw : Fin m→Fin (hostOrder b)→Bool}

variable (J : OddRow m) (P : J.OddReceipt A.residual L.special raw)
variable (M : Fin J.anchored.length→Named A)
  (N : Fin J.passing.length→Named A) (Q : Fin t→Named A)

def whole := append M (append N Q)

theorem whole_edge_bill
    (m : ∀ i,(M i).menu.heldEdges.Perm [P.edge (.anchored i)])
    (n : ∀ i,(N i).menu.heldEdges.Perm [P.edge (.passing (i,false)),P.edge (.passing (i,true))])
    (q : ∀ i,(Q i).menu.heldEdges=[]) :
    (edgeBill (whole J M N Q)).Perm (OddRow.oddEdges A.residual L.special) := by
  have e₁ := ofFn_flatMap_perm (fun i => (M i).menu.heldEdges)
    (fun i => [P.edge (.anchored i)]) m
  have e₂ := ofFn_flatMap_perm (fun i => (N i).menu.heldEdges)
    (fun i => [P.edge (.passing (i,false)),P.edge (.passing (i,true))]) n
  have eq : edgeBill Q=[] := by simp [edgeBill,q]
  rw [whole,edge_append,edge_append,eq,List.append_nil]
  simp only [edgeBill,List.flatMap_def,List.map_ofFn,Function.comp_def]
  refine (e₁.append e₂).trans ?_
  have z₁ : (List.ofFn (fun i => [P.edge (OddRow.Role.anchored i)])).flatten =
      ((List.finRange J.anchored.length).map OddRow.Role.anchored).map P.edge := by
    have e : List.ofFn (fun i => [P.edge (OddRow.Role.anchored i)]) =
        ((List.finRange J.anchored.length).map (P.edge ∘ OddRow.Role.anchored)).map (fun x => [x]) := by
      simp [List.finRange,List.map_ofFn,Function.comp_def]
    rw [e,List.map_map]
    induction (List.finRange J.anchored.length) with
    | nil => rfl
    | cons i L ih => simp [Function.comp_def] at ih ⊢; exact ih
  have z₂ : (List.ofFn (fun i => [P.edge (OddRow.Role.passing (i,false)),
       P.edge (OddRow.Role.passing (i,true))])).flatten =
      ((List.finRange J.passing.length).flatMap fun i =>
        [OddRow.Role.passing (i,false),OddRow.Role.passing (i,true)]).map P.edge := by
    have e : List.ofFn (fun i => [P.edge (OddRow.Role.passing (i,false)),
         P.edge (OddRow.Role.passing (i,true))]) =
        (List.finRange J.passing.length).map (fun i =>
         [P.edge (OddRow.Role.passing (i,false)),P.edge (OddRow.Role.passing (i,true))]) := by
      simp [List.finRange,List.map_ofFn,Function.comp_def]
    rw [e,List.map_flatMap]
    rfl
  rw [z₁,z₂,←List.map_append]
  exact P.advertised_edges

theorem whole_unique
    (mRow : ∀ i,(M i).addr.1=J.anchored.get i)
    (nRow : ∀ i,(N i).addr.1=J.passing.get i)
    (qInj : ∀ {i j},(Q i).addr.1=(Q j).addr.1→i=j)
    (qOut : ∀ i,(Q i).addr.1∉J.anchored++J.passing) :
    ∀ {i j},(whole J M N Q i).addr.1=(whole J M N Q j).addr.1→i=j := by
  have first {i j} (eq : (M i).addr.1=(M j).addr.1) : i=j := by
    rw [mRow,mRow] at eq
    exact Fin.ext (J.anchorDistinct.eq_of_getElem_eq i.isLt j.isLt eq)
  have second {i j} (eq : (N i).addr.1=(N j).addr.1) : i=j := by
    rw [nRow,nRow] at eq
    exact Fin.ext (J.passDistinct.eq_of_getElem_eq i.isLt j.isLt eq)
  have tail {i j : Fin (J.passing.length+t)}
      (eq : (append N Q i).addr.1=(append N Q j).addr.1) : i=j :=
    unique N Q (@second) (@qInj) (fun i j h =>
      qOut j (List.mem_append_right _ (h ▸ nRow i ▸ List.get_mem ..))) eq
  apply unique M (append N Q) (@first) (@tail)
  intro i j
  refine Fin.addCases (motive:=fun j => (M i).addr.1≠(append N Q j).addr.1) ?_ ?_ j
  · intro j h
    simp only [append,Fin.addCases_left,mRow,nRow] at h
    exact J.separate _ (List.get_mem ..) (h.symm ▸ List.get_mem ..)
  · intro j h
    simp only [append,Fin.addCases_right,mRow] at h
    exact qOut j (List.mem_append_left _ (h ▸ List.get_mem ..))

variable (o : Fin (hostOrder b))

/-- Local observations inherited from B, before masking a job's own
advertised reserved positions. -/
structure RawJob (K : Named A) (o : Fin (hostOrder b)) : Prop where
  length : originalLength K.addr+1≤12
  width : K.menu.fixed.length≤5
  clear : ∀ i∉K.menu.fixed,∀ j∈K.menu.fixed,
    (PathMenu.line (originalLength K.addr)).Adj i j→K.menu.names j≠o
  measure : ∀ i∉K.menu.fixed,∀ X : List (Fin (hostOrder b)),
    X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
    100*oddRadius (hostOrder b)<(PathMenu.eligible A.residual K.raw i X).length

theorem all_actual (guard : Named A→Prop) (a : ∀ i,guard (M i)) (p : ∀ i,guard (N i))
    (r : ∀ i,guard (Q i)) (i : Fin (J.anchored.length+(J.passing.length+t))) :
    guard (whole J M N Q i) := by
  refine Fin.addCases (motive := fun i => guard (whole J M N Q i)) ?_ ?_ i
  · intro k
    simpa only [whole,append,Fin.addCases_left] using a k
  · intro k
    refine Fin.addCases (motive := fun k => guard (whole J M N Q (k.natAdd J.anchored.length))) ?_ ?_ k
    · intro k
      simpa only [whole,append,Fin.addCases_right,Fin.addCases_left] using p k
    · intro k
      simpa only [whole,append,Fin.addCases_right] using r k

/-- Complete the odd payment once the selected original roster and
its single explicit fixed-site precharge have been supplied. No row,
edge or menu guard is imposed on the eventual completed sweep. -/
theorem run (d : CropAddress C)
    (mRow : ∀ i,(M i).addr.1=J.anchored.get i)
    (nRow : ∀ i,(N i).addr.1=J.passing.get i)
    (qInj : ∀ {i j},(Q i).addr.1=(Q j).addr.1→i=j)
    (qOut : ∀ i,(Q i).addr.1∉J.anchored++J.passing)
    (rows : J.anchored.length+(J.passing.length+t)≤hostOrder b)
    (mEdge : ∀ i,(M i).menu.heldEdges.Perm [P.edge (.anchored i)])
    (nEdge : ∀ i,(N i).menu.heldEdges.Perm [P.edge (.passing (i,false)),P.edge (.passing (i,true))])
    (qEdge : ∀ i,(Q i).menu.heldEdges=[])
    (anchorNamed : ∀ i (h : i∈OddActual.anchored A L.special),∃ k,
      (M k).addr=(⟨i,(OddActual.uniqueTip A L.special i h).1⟩ : CropAddress C))
    (mRaw : ∀ i,RawJob (M i) L.special) (nRaw : ∀ i,RawJob (N i) L.special)
    (qRaw : ∀ i,RawJob (Q i) L.special)
    (fixed : ∀ x≠L.special,column (siteBill M L.special++siteBill N L.special++siteBill Q L.special) x≤
      oddRadius (hostOrder b)) :
    ∃ S : Sweep A,
      (∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special → e∈S.edges) ∧
      (∀ a,startAt A a=L.special ∨ stopAt A a=L.special → a∈S.before) ∧
      S.before=(List.finRange (J.anchored.length+(J.passing.length+t))).map
        (fun i => (whole J M N Q i).addr) ∧
      ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b) := by
  let R := whole J M N Q
  have one {i j} : (R i).addr.1=(R j).addr.1→i=j := whole_unique J M N Q mRow nRow qInj qOut
  have e := whole_edge_bill J P M N Q mEdge nEdge qEdge
  have paid : (Work.plannedEdges (Named.works A R)).Perm (OddRow.oddEdges A.residual L.special) :=
    by rw [edge_eq]; exact e
  have capped (x) (hx : x≠L.special) : edgeIncidence x (Work.plannedEdges (Named.works A R))≤1 :=
    by rw [edgeIncidence_perm x paid]; exact P.head_incidence x hx
  have dp : (Work.plannedEdges (Named.works A R)).Nodup :=
    paid.nodup_iff.mpr (OddRow.oddEdges_nd _ _)
  have needed (a : J.Role) : ∃ i,P.edge a∈(R i).menu.heldEdges := by
    have h := paid.symm.subset (P.physical a)
    rw [edge_eq,edgeBill] at h
    obtain ⟨K,hK,he⟩ := List.mem_flatMap.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hK
    exact ⟨i,he⟩
  have label (i) (h : i∈OddActual.anchored A L.special) : ∃ k,
      (R k).addr=(⟨i,(OddActual.uniqueTip A L.special i h).1⟩ : CropAddress C) := by
    obtain ⟨k,eq⟩ := anchorNamed i h
    exact ⟨k.castAdd (J.passing.length+t),by simpa only [R,whole,append,Fin.addCases_left] using eq⟩
  have stock (x) (hx : x≠L.special) :
      column (Work.plannedSites (Named.works A R)) x≤oddRadius (hostOrder b) := by
    rw [column_sites _ _ _ hx]
    simpa only [R,whole,site_append,List.append_assoc] using fixed x hx
  have rJob := all_actual J M N Q (fun K => RawJob K L.special) mRaw nRaw qRaw
  exact odd_sweep_sqrt J P R d (@one) rows needed label dp stock capped
    (fun i => (rJob i).length) (fun i => (rJob i).width)
    (fun i => (rJob i).clear) (fun i => (rJob i).measure)

end BHPT.PathCase.StageG.OddCatalogue
