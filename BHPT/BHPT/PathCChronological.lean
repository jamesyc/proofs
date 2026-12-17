module
public import BHPT.PathCEarlyDeck
public import BHPT.PathCaseRunCompose

@[expose] public section

/-! The matched diagonal sweep starts in the physical graph left by the
odd-host sweep. Lifting a receipt out of that subgraph changes neither its
visits nor its debits. In particular an already paid matched edge is not
reserved again. -/
namespace BHPT.PathCase.CPrecharge.Work
open BHPT.SmallCore
variable {v g : Nat} {G H : Graph v}

def lift (sub : G.edges ⊆ H.edges) (J : Work G g) : Work H g :=
  ⟨J.serial,J.guest,J.length,J.anchors,J.free,fun _ h => sub (J.live h)⟩

def Bill.lift (sub : G.edges ⊆ H.edges) (P : Bill (G:=G) (g:=g)) :
    Bill (G:=H) (g:=g) :=
  ⟨Work.lift sub P.job,P.walk.lift sub,P.fixed,P.free⟩

@[simp] theorem Bill.lift_job (sub : G.edges ⊆ H.edges)
    (P : Bill (G:=G) (g:=g)) : (P.lift sub).job=Work.lift sub P.job := rfl

theorem lift_physical (sub : G.edges ⊆ H.edges) (P : List (Bill (G:=G) (g:=g))) :
    physical (entries (P.map (Bill.lift sub))) = physical (entries P) := by
  simp [physical,entries,Bill.lift,Bill.entry,List.flatMap_map]
  rfl

theorem lift_plannedEdges (sub : G.edges ⊆ H.edges) (W : List (Work G g)) :
    plannedEdges (W.map (lift sub)) = plannedEdges W := by
  simp [plannedEdges,lift,List.flatMap_map]

theorem lift_sep (sub : G.edges ⊆ H.edges) {P : List (Bill (G:=G) (g:=g))}
    (h : P.Pairwise Bill.separate) : (P.map (Bill.lift sub)).Pairwise Bill.separate :=
  List.pairwise_map.mpr (h.imp (fun sep i j same hit => sep i j same hit))

end BHPT.PathCase.CPrecharge.Work

namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

theorem Sweep.remainder_sub : S.remainder.edges ⊆ A.residual.edges :=
  fun _ h => (Hall.mem_without.mp h).1

def Sweep.liftWorks (W : List (Work S.remainder m)) : List (CWork A) :=
  W.map (Work.lift S.remainder_sub)

/-- Both fixed and free placements in the next pass must avoid visits
already made in that same guest. No future mask is imposed on earlier work. -/
structure Sweep.NextSafe (W : List (Work S.remainder m)) : Prop where
  fixed : ∀ J∈W,∀ i∈J.anchors.fixed,¬S.occupied J.guest (J.anchors.names i)
  free : ∀ J∈W,∀ i x,J.free i x=true→¬S.occupied J.guest x

theorem Sweep.matchedAlready (i : Fin b) (h : L.arc (i,i) ∈ A.residual.edges) :
    L.arc (i,i) ∈ S.edges ∨ L.arc (i,i) ∈ S.remainder.edges := by
  by_cases hp : L.arc (i,i) ∈ S.edges
  · exact .inl hp
  · exact .inr (Hall.mem_without.mpr ⟨h,hp⟩)

/-- Real rather than advertised payment suffices for the downstream live
condition. This accounts for incidental matched edges paid in the odd pass. -/
theorem Sweep.live_of_actual
    (h : ∀ e∈A.residual.edges,
      e.low=L.special ∨ e.high=L.special ∨ (∃ i,e=L.arc (i,i)) → e∈S.edges) :
    Live L S.remainder := by
  have z (e) (he : e ∈ S.remainder.edges) :
      ¬(e.low=L.special ∨ e.high=L.special ∨ (∃ i,e=L.arc (i,i))) :=
    fun p => (Hall.mem_without.mp he).2 (h e (S.remainder_sub he) p)
  exact ⟨fun e he => ⟨fun p => z e he (.inl p),fun p => z e he (.inr (.inl p))⟩,
    fun i hi => z _ hi (.inr (.inr ⟨i,rfl⟩))⟩

/-- Join the two real payments with one immutable original-crop binding.
The stated edge order is literal, not an equality up to a relabelling. -/
theorem Sweep.join {W : List (Work S.remainder m)}
    (names : Binding A (S.W++S.liftWorks W))
    (unchanged : ∀ J∈S.W,names.owner J=S.labels.owner J)
    (safe : S.NextSafe W)
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (jobs : (P.map Work.Bill.job).Perm W)
    (nd : (physical (Work.entries P)).Nodup)
    (sep : P.Pairwise Work.Bill.separate)
    (paid : Work.plannedEdges W ⊆ physical (Work.entries P)) :
    ∃ T : Sweep A, T.W=S.W++S.liftWorks W ∧
      T.edges=S.edges++physical (Work.entries P) ∧
      T.before=S.before++(S.liftWorks W).map names.owner ∧
      T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub) := by
  let Q := P.map (Work.Bill.lift S.remainder_sub)
  have graphEq : physical (Work.entries Q)=physical (Work.entries P) :=
    Work.lift_physical S.remainder_sub P
  have physicalEq : physical (Work.entries (S.bills++Q))=S.edges++physical (Work.entries P) := by
    rw [Work.entries,List.map_append,physical,List.flatMap_append]
    change physical (Work.entries S.bills)++physical (Work.entries Q)=_
    rw [graphEq]
    rfl
  have cross (p : SweepBill A) (hp : p∈S.bills) (q : SweepBill A) (hq : q∈Q) :
      Work.Bill.separate p q := by
    obtain ⟨Q0,hQ0,rfl⟩ := List.mem_map.mp hq
    have inW := jobs.subset (List.mem_map.mpr ⟨Q0,hQ0,rfl⟩)
    intro i j row eq
    change p.job.guest=Q0.job.guest at row
    change p.walk.site i=Q0.walk.site j at eq
    have old : S.occupied Q0.job.guest (Q0.walk.site j) := ⟨p,hp,row,i,eq⟩
    by_cases fixed : j∈Q0.job.anchors.fixed
    · exact safe.fixed _ inW j fixed (Q0.fixed j fixed ▸ old)
    · exact safe.free _ inW j _ (Q0.free j fixed) old
  have graphApart (e) (he : e ∈ S.edges) (f) (hf : f∈physical (Work.entries P)) (eq : e=f) : False := by
    subst f
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact (Hall.mem_without.mp (p.route.edge_mem_graph i)).2 he
  let T : Sweep A := {
    W := S.W++S.liftWorks W
    labels := names
    bills := S.bills++Q
    jobs := by
      rw [List.map_append]
      apply S.jobs.append
      simpa [Q,Sweep.liftWorks,List.map_map,Function.comp_def] using jobs.map (Work.lift S.remainder_sub)
    distinct := by
      rw [physicalEq]
      exact List.nodup_append.mpr ⟨S.distinct,nd,graphApart⟩
    separate := List.pairwise_append.mpr ⟨S.separate,Work.lift_sep _ sep,cross⟩
    paid := by
      rw [physicalEq]
      intro e he
      rw [Work.plannedEdges,List.flatMap_append] at he
      change e ∈ Work.plannedEdges S.W ++ Work.plannedEdges (S.liftWorks W) at he
      rw [Sweep.liftWorks,Work.lift_plannedEdges] at he
      rcases List.mem_append.mp he with h|h
      · exact List.mem_append_left _ (S.paid h)
      · exact List.mem_append_right _ (paid h)
  }
  refine ⟨T,rfl,physicalEq,?_,rfl⟩
  change (S.W++S.liftWorks W).map names.owner = S.before++_
  rw [List.map_append,List.map_congr_left unchanged]
  rfl

/-- Exact executable splice: run the existing bounded greedy menu in the
post-odd graph, use its own measured visit cap, and obtain a clean final
remainder if the prescribed local roles cover the physical unpaid diagonal. -/
theorem Sweep.followMatched {W : List (Work S.remainder m)}
    (names : Binding A (S.W++S.liftWorks W))
    (unchanged : ∀ J∈S.W,names.owner J=S.labels.owner J)
    (safe : S.NextSafe W)
    (odd : ∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges)
    (reserve : ∀ i,L.arc (i,i)∈S.remainder.edges→L.arc (i,i)∈Work.plannedEdges W)
    (ignore : List (Fin (hostOrder b))) (r f d rows hot maxLen : Nat)
    (H : Work.Input W ignore r f d rows hot maxLen) :
    ∃ T : Sweep A, Live L T.remainder ∧
      T.before=S.before++(S.liftWorks W).map names.owner ∧
      ∃ P : List (Work.Bill (G:=S.remainder) (g:=m)),
        T.edges=S.edges++physical (Work.entries P) ∧
        T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub) ∧
        ∀ x,column (visits (Work.entries P)) x≤r+column (Work.plannedSites W) x := by
  obtain ⟨P,jobs,nd,sep,pay,cap⟩ := Work.sweep W ignore r f d rows hot maxLen H
  obtain ⟨T,_,edges,before,bills⟩ := S.join names unchanged safe P jobs nd sep pay
  refine ⟨T,T.live_of_actual ?_,before,P,edges,bills,cap⟩
  intro e he kind
  rw [edges]
  rcases kind with h|h|⟨i,rfl⟩
  · exact List.mem_append_left _ (odd e he (.inl h))
  · exact List.mem_append_left _ (odd e he (.inr h))
  · rcases S.matchedAlready (L:=L) i he with before|after
    · exact List.mem_append_left _ before
    · exact List.mem_append_right _ (pay (reserve i after))

end BHPT.PathCase.StageG
