module
public import BHPT.PathCaseCSweep
public import BHPT.PathCaseOuterRejoin

@[expose] public section

/-! The named C payments are tied back to true original crop IDs.
An anonymous list of short paths cannot be used here. The two
original crop endpoints, originally installed labels, and the
outside physical edges are all tied to the same paid list. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} (A : Exterior C b)

def originalLength (a : CropAddress C) :=
  ((C a.1).kind a.2).length

def leftEnd (a : CropAddress C) : Fin (hostOrder b) :=
  A.image a.1 (((C a.1).request a.2).site 0)

def rightEnd (a : CropAddress C) : Fin (hostOrder b) :=
  A.image a.1 (((C a.1).request a.2).site (Fin.last (originalLength a)))

abbrev CWork := Work A.residual m

structure Binding (W : List (CWork A)) where
  once : W.Nodup
  owner : CWork A→CropAddress C
  nameless : ∀ J∈W,∀ K∈W,owner J=owner K→J=K
  length : ∀ J∈W,J.length=originalLength (owner J)
  row : ∀ J∈W,J.guest=(owner J).1
  left : ∀ J∈W,(0:Fin (J.length+1))∈J.anchors.fixed ∧
    J.anchors.names 0=leftEnd A (owner J)
  right : ∀ J∈W,Fin.last J.length∈J.anchors.fixed ∧
    J.anchors.names (Fin.last J.length)=rightEnd A (owner J)
  freeOld : ∀ J∈W,∀ i x,¬(C (owner J).1).cutInterior x →
    J.free i (A.image (owner J).1 x)=false
  fixedOld : ∀ J∈W,∀ i∈J.anchors.fixed,0<i.val → i.val<J.length → ∀ x,
    ¬(C (owner J).1).cutInterior x→
      J.anchors.names i≠A.image (owner J).1 x

structure PaidOriginal (G : Graph (hostOrder b)) where
  early : CropAddress C→Prop
  route : ∀ a,early a→Run A.residual (originalLength a)
  start : ∀ a h,(route a h).site 0=leftEnd A a
  finish : ∀ a h,(route a h).site (Fin.last _)=rightEnd A a
  old : ∀ a h x,¬(C a.1).cutInterior x→ ¬(route a h).interior (A.image a.1 x)
  guest : ∀ a d ha hd x,a.1=d.1→(route a ha).interior x→(route d hd).interior x→a=d
  physical : ∀ a d ha hd e,e∈(route a ha).edges→e∈(route d hd).edges→a=d
  out : ∀ a ha e,e∈(route a ha).edges→e∉G.edges

private theorem separation {G : Graph v} {g : Nat} (B : List (Work.Bill (G:=G) (g:=g)))
    (sep : B.Pairwise Work.Bill.separate) {a d : Work.Bill (G:=G) (g:=g)}
    (ha : a∈B) (hd : d∈B) (i : Fin (a.job.length+1)) (j : Fin (d.job.length+1))
    (same : a.job.guest=d.job.guest) (meet : a.walk.site i=d.walk.site j) : a=d := by
  induction B with
  | nil => cases ha
  | cons x B ih =>
    have p := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp ha with e|e <;> rcases List.mem_cons.mp hd with f|f
    · exact e.trans f.symm
    · subst a
      exact False.elim (p.1 d f i j same meet)
    · subst d
      exact False.elim (p.1 a e j i same.symm meet.symm)
    · exact ih p.2 e f

private theorem length_transport {v k l : Nat} {G : Graph v} (e : k=l) (R : Run G k) :
    ((e ▸ R : Run G l).site 0=R.site 0) ∧
    ((e ▸ R : Run G l).site (Fin.last l)=R.site (Fin.last k)) ∧
    (∀ x,(e ▸ R : Run G l).interior x↔R.interior x) ∧
    (e ▸ R : Run G l).edges=R.edges := by
  subst l
  exact ⟨rfl,rfl,fun _ => Iff.rfl,rfl⟩

theorem original_trace (W : List (CWork A)) (D : Binding A W)
    (P : List (Work.Bill (G:=A.residual) (g:=m)))
    (jobs : (P.map Work.Bill.job).Perm W)
    (nd : (physical (Work.entries P)).Nodup) (apart : P.Pairwise Work.Bill.separate) :
    ∃ R : PaidOriginal A (GraphRemainder A.residual (physical (Work.entries P))),
      (∀ a,R.early a↔∃ J∈W,D.owner J=a) ∧
      (∀ e∈physical (Work.entries P),∃ a h,e∈(R.route a h).edges) ∧
      ∀ a (h : R.early a),∃ Q∈P,D.owner Q.job=a ∧
        (∀ x,(R.route a h).interior x↔Q.walk.interior x) ∧ (R.route a h).edges=Q.walk.edges := by
  let early (a : CropAddress C) := ∃ J∈W,D.owner J=a
  have exists_bill (a : CropAddress C) (h : early a) : ∃ Q∈P,D.owner Q.job=a := by
    obtain ⟨J,hm,rfl⟩ := h
    obtain ⟨Q,hm,eq⟩ := List.mem_map.mp (jobs.symm.subset hm)
    exact ⟨Q,hm,congrArg D.owner eq⟩
  let pick (a : CropAddress C) (h : early a) := Classical.choose (exists_bill a h)
  have mem (a) (h : early a) : pick a h∈P := (Classical.choose_spec (exists_bill a h)).1
  have addr (a) (h : early a) : D.owner (pick a h).job=a := (Classical.choose_spec (exists_bill a h)).2
  have inW (a) (h : early a) : (pick a h).job∈W :=
    jobs.subset (List.mem_map.mpr ⟨pick a h,mem a h,rfl⟩)
  have len (a) (h : early a) : (pick a h).job.length=originalLength a := by
    exact (D.length _ (inW a h)).trans (congrArg originalLength (addr a h))
  let pay (a) (h : early a) : Run A.residual (originalLength a) :=
    (len a h) ▸ (pick a h).walk
  have start0 (a) (h : early a) : (pay a h).site 0=(pick a h).walk.site 0 :=
    (length_transport (len a h) (pick a h).walk).1
  have stop0 (a) (h : early a) : (pay a h).site (Fin.last _)=(pick a h).walk.site (Fin.last _) :=
    (length_transport (len a h) (pick a h).walk).2.1
  have int0 (a) (h : early a) (x : Fin (hostOrder b)) :
      (pay a h).interior x↔(pick a h).walk.interior x :=
    (length_transport (len a h) (pick a h).walk).2.2.1 x
  have edg0 (a) (h : early a) : (pay a h).edges=(pick a h).walk.edges :=
    (length_transport (len a h) (pick a h).walk).2.2.2
  refine ⟨⟨early,pay,?_,?_,?_,?_,?_,?_⟩,fun a => Iff.rfl,?_,?_⟩
  · intro a ha
    rw [start0 a ha,(pick a ha).fixed 0 (D.left _ (inW a ha)).1]
    exact (D.left _ (inW a ha)).2.trans (congrArg (leftEnd A) (addr a ha))
  · intro a ha
    rw [stop0 a ha,(pick a ha).fixed _ (D.right _ (inW a ha)).1]
    exact (D.right _ (inW a ha)).2.trans (congrArg (rightEnd A) (addr a ha))
  · intro a ha x x0 hx
    obtain ⟨i,i0,i1,e⟩ := (int0 a ha _).mp hx
    let J := (pick a ha).job
    have z := addr a ha
    change D.owner J=a at z
    by_cases j : i∈J.anchors.fixed
    · have q := D.fixedOld J (inW a ha) i j i0 i1
      rw [z] at q
      exact q x x0 (((pick a ha).fixed i j).symm.trans e)
    · have q := D.freeOld J (inW a ha) i
      rw [z] at q
      have d := (pick a ha).free i j
      rw [e,q x x0] at d
      cases d
  · intro a d ha hd x g ua ud
    obtain ⟨i,_,_,m⟩ := (int0 a ha x).mp ua
    obtain ⟨j,_,_,n⟩ := (int0 d hd x).mp ud
    have row := (D.row _ (inW a ha)).trans ((congrArg Sigma.fst (addr a ha)).trans
      (g.trans ((congrArg Sigma.fst (addr d hd)).symm.trans (D.row _ (inW d hd)).symm)))
    have same := separation P apart (mem a ha) (mem d hd) i j row (m.trans n.symm)
    exact (addr a ha).symm.trans ((congrArg (D.owner ∘ Work.Bill.job) same).trans (addr d hd))
  · intro a d ha hd x ua ud
    rw [edg0 a ha] at ua
    rw [edg0 d hd] at ud
    have nd' : (P.flatMap fun Q => Q.walk.edges).Nodup := by
      simpa [physical,Work.entries,List.flatMap_map,Function.comp_def,Work.Bill.entry] using nd
    have eq := FStock.PaidRuns.unique_owner nd' (mem a ha) (mem d hd) ua ud
    exact (addr a ha).symm.trans ((congrArg (D.owner ∘ Work.Bill.job) eq).trans (addr d hd))
  · intro a ha e m unused
    have m' : e∈physical (Work.entries P) := List.mem_flatMap.mpr ⟨(pick a ha).entry,
      List.mem_map.mpr ⟨pick a ha,mem a ha,rfl⟩,(edg0 a ha) ▸ m⟩
    exact (Hall.mem_without.mp unused).2 m'

  · intro e he
    obtain ⟨entry,hm,ec⟩ := List.mem_flatMap.mp he
    obtain ⟨Bill,hBill,rfl⟩ := List.mem_map.mp hm
    let a := D.owner Bill.job
    have aE : early a :=
      ⟨Bill.job,jobs.subset (List.mem_map.mpr ⟨Bill,hBill,rfl⟩),rfl⟩
    have b := D.nameless _ (inW a aE) Bill.job (jobs.subset (List.mem_map.mpr ⟨Bill,hBill,rfl⟩)) (addr a aE)
    have n : (P.flatMap fun R => [R.job]).Nodup := by
      have H := jobs.nodup_iff.mpr D.once
      have f (L : List (Work.Bill (G:=A.residual) (g:=m))) :
          (L.flatMap fun R => [R.job])=L.map Work.Bill.job := by
        induction L with
        | nil => rfl
        | cons x L ih => simp [ih]
      rw [f]
      exact H
    have v := FStock.PaidRuns.unique_owner n (mem a aE) hBill
      (show Bill.job∈[(pick a aE).job] from by simp [b]) (by simp)
    refine ⟨a,aE,?_⟩
    rw [edg0 a aE,v]
    exact ec

  · intro a ha
    exact ⟨pick a ha,mem a ha,addr a ha,int0 a ha,edg0 a ha⟩

theorem original_receipt (W : List (CWork A)) (D : Binding A W)
    (P : List (Work.Bill (G:=A.residual) (g:=m)))
    (jobs : (P.map Work.Bill.job).Perm W)
    (nd : (physical (Work.entries P)).Nodup) (apart : P.Pairwise Work.Bill.separate) :
    ∃ R : PaidOriginal A (GraphRemainder A.residual (physical (Work.entries P))),
      (∀ a,R.early a↔∃ J∈W,D.owner J=a) ∧
      ∀ e∈physical (Work.entries P),∃ a h,e∈(R.route a h).edges := by
  obtain ⟨R,K,S,_⟩ := original_trace A W D P jobs nd apart
  exact ⟨R,K,S⟩

end BHPT.PathCase.CPrecharge
