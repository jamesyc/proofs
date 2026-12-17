module
public import BHPT.AtomDecompPayment
public import BHPT.AtomBulkFinishLabels
public import BHPT.AtomAnchorPayment

@[expose] public section

/-! Incidences are charged to true original edges and to recorded
predecessors, not to the much smaller set of *distinct* physical pairs.
This distinction matters when two different guests activate the same
physical pair: they consume two units. -/
namespace BHPT.AtomPrep
open Binary Nibble PinMerge

variable {T : Tree} {K : Nat}

namespace OriginalAtom
variable (A : OriginalAtom T K)

/-- The path between distinct boundary sites starts with a free site.
This works for a singleton atom too. -/
theorem path_through {p q} (a : p∈A.fixed) (b : q∈A.fixed) (ne : p≠q) :
    ∃ c : T.graph.Path p q, ∃ u∈A.free, ∃ tail,c.tail=u::tail := by
  obtain ⟨u,m,e⟩ := A.contact p a
  obtain ⟨v,n,f⟩ := A.contact q b
  obtain ⟨r⟩ := A.connected u m v n
  have inside := T.graph.inside_of_induced_walk A.free m r.isWalk
  have po : p∉u::r.tail := fun h => A.fresh p (inside p h) a
  have qo : q∉p::u::r.tail := fun h =>
    (List.mem_cons.mp h).elim (fun eq => ne eq.symm) (fun x => A.fresh q (inside q x) b)
  exact ⟨(r.liftInduced.prepend e po).extend (T.graph.adj_symm f) qo,u,m,
    r.tail++[q],rfl⟩

end OriginalAtom

namespace AnchorTopology
variable {D : AnchorTopology T K} (h : D.Sound)
include h

theorem common_fixed {A B} (a : A∈D.atoms) (b : B∈D.atoms) {p q}
    (ne : p≠q) (pa : p∈A.fixed) (qa : q∈A.fixed) (pb : p∈B.fixed)
    (qb : q∈B.fixed) : A=B := by
  obtain ⟨c,u,m,l,r⟩ := A.path_through pa qa ne
  obtain ⟨d,v,n,k,s⟩ := B.path_through pb qb ne
  have same := T.acyclic c d
  rw [r,s] at same
  exact h.freeUnique _ a _ b u m ((List.cons.inj same).1.symm ▸ n)

theorem fixed_no_hub {A} (a : A∈D.atoms) {p} (b : p∈A.fixed) : p∉D.hubs := by
  intro hub
  obtain ⟨x,m,e⟩ := A.contact p b
  have out := ((h.freeCover _).mp ⟨A,a,m⟩).1
  have no : x∉D.skeleton := fun s => out (List.mem_append_left _ (List.mem_append_left _ s))
  have pin := (h.pinsExact p x).mpr ⟨hub,no,e⟩
  exact out (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p,hub,pin⟩)))

theorem bridge_side {p q} (s : D.Spanned p q) :
    (p∈D.newOrder ∧ q∈D.bridge p) ∨ (q∈D.newOrder ∧ p∈D.bridge q) := by
  obtain ⟨ne,A,a,u,v⟩ := s
  have pq : D.Spanned p q := ⟨ne,A,a,u,v⟩
  have qp : D.Spanned q p := ⟨ne.symm,A,a,v,u⟩
  have hp := List.mem_append.mp (h.boundaryRole A a p u)
  have hq := List.mem_append.mp (h.boundaryRole A a q v)
  rcases hp with o₁|n₁ <;> rcases hq with o₂|n₂
  · exact False.elim (h.noOldSpan p o₁ q o₂ pq)
  · exact .inr ⟨n₂,(h.bridgeExact q p).mpr ⟨n₂,.inl o₁,pq⟩⟩
  · exact .inl ⟨n₁,(h.bridgeExact p q).mpr ⟨n₁,.inl o₂,qp⟩⟩
  · rcases Nat.lt_trichotomy (D.newOrder.idxOf p) (D.newOrder.idxOf q) with lt|eq|gt
    · exact .inr ⟨n₂,(h.bridgeExact q p).mpr ⟨n₂,.inr ⟨n₁,lt⟩,pq⟩⟩
    · have i := List.idxOf_lt_length_of_mem n₁
      have j := List.idxOf_lt_length_of_mem n₂
      have k : D.newOrder[D.newOrder.idxOf p] = D.newOrder[D.newOrder.idxOf q] := by
        exact congrArg D.newOrder.get (show (⟨_,i⟩ : Fin D.newOrder.length) = ⟨_,j⟩ from Fin.ext eq)
      exact False.elim (ne ((List.getElem_idxOf i).symm.trans (k.trans (List.getElem_idxOf j))))
    · exact .inl ⟨n₁,(h.bridgeExact p q).mpr ⟨n₁,.inr ⟨n₂,gt⟩,qp⟩⟩

theorem earlier_irreflexive {a p} (m : p∈D.earlier a) : p≠a := by
  rcases List.mem_append.mp m with d|b
  · exact Graph.adj_ne ((h.directExact _ _).mp d).2.2
  · exact ((h.bridgeExact _ _).mp b).2.2.1

end AnchorTopology

/-- Ordered original identities (guest, later anchor, predecessor). -/
abbrev AnchorPair {g : Nat} (F : Family g) :=
  (i : Fin g) × (Fin (F i).order × Fin (F i).order)

namespace AtomDecomposition

variable {g v : Nat} {F : Family g} (D : AtomDecomposition F K)

def IsBridge (b : AnchorPair F) : Prop :=
  b.2.1∈(D b.1).newOrder ∧ b.2.2∈(D b.1).bridge b.2.1

def owns (a : Fin D.jobs.length) (b : AnchorPair F) : Prop :=
  ∃ A : OriginalAtom (F b.1) K, D.job a=⟨b.1,A⟩ ∧ b.2.1∈A.fixed ∧ b.2.2∈A.fixed

theorem job_assigned {i : Fin g} {a : Fin D.jobs.length} {A}
    (e : D.job a=⟨i,A⟩) : A∈(D i).atoms :=
  D.jobs_mem.mp (e ▸ (show D.job a∈D.jobs from List.get_mem _ _))

theorem bridge_injection (h : D.Sound) {a c b}
    (act : D.IsBridge b) (ha : D.owns a b) (hc : D.owns c b) : a=c := by
  obtain ⟨A,e,p,q⟩ := ha
  obtain ⟨B,d,r,s⟩ := hc
  have ne : b.2.2≠b.2.1 := (((h b.1).bridgeExact _ _).mp act.2).2.2.1
  have ab := AnchorTopology.common_fixed (h b.1) (D.job_assigned e) (D.job_assigned d)
    ne q p s r
  subst B
  exact Decomp.get_inj (D.jobs_distinct h) (e.trans d.symm)

/-- The immutable activation is witnessed even before labeling. -/
theorem two_ports (h : D.Sound) (a : Fin D.jobs.length) {p q}
    (u : p∈(D.job a).2.fixed) (w : q∈(D.job a).2.fixed) (ne : p≠q) :
    ∃ b : AnchorPair F, D.IsBridge b ∧ D.owns a b ∧
      (b=⟨(D.job a).1,(p,q)⟩ ∨ b=⟨(D.job a).1,(q,p)⟩) := by
  have span : (D (D.job a).1).Spanned p q := ⟨ne,_,D.job_mem a,u,w⟩
  rcases AnchorTopology.bridge_side (h _) span with l|r
  · exact ⟨⟨_,(p,q)⟩,l,⟨_,rfl,u,w⟩,.inl rfl⟩
  · exact ⟨⟨_,(q,p)⟩,r,⟨_,rfl,w,u⟩,.inr rfl⟩

theorem bridge_onto (h : D.Sound) {b} (act : D.IsBridge b) :
    ∃ a : Fin D.jobs.length,D.owns a b := by
  obtain ⟨_,A,m,q,p⟩ := (((h b.1).bridgeExact _ _).mp act.2).2.2
  obtain ⟨a,e⟩ := List.mem_iff_get.mp (D.jobs_mem.mpr m)
  exact ⟨a,A,e,p,q⟩

/-- Each original nonhub has bounded true degree. This is inherited
by every crop without a changed bound. -/
def NonhubCap (t : Nat) : Prop :=
  ∀ i,∀ p, p∉(D i).hubs → (F i).graph.degree p≤t

theorem cap_of_cuts (P : (i : Fin g)→Decomp.Plan (F i) K) (t : Nat)
    (cut : ∀ i,(P i).hubCut≤t) (same : ∀ i,(D i).hubs=(P i).topology.hubs) :
    D.NonhubCap t := by
  intro i p m
  rw [same] at m
  exact Nat.le_trans (Nat.le_of_not_lt (fun b => m ((P i).hub_iff.mpr b))) (cut i)

namespace Installed

variable {D} (I : D.Installed v)

theorem attached (a) : (I.templates a).attached := by
  exact atom_tree_attached _ (D.job a).2.tree _ _ _ (D.job a).2.ports_small
    (fun i => ⟨(D.job a).2.child i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩) _ _ _

theorem fixed_iff {a x} :
    atomDeficitMask I.templates (.inr x) a=true ↔
      ∃ p∈(D.job a).2.fixed,I.label (D.job a).1 p=x := by
  change decide (x∈(List.finRange (D.job a).2.fixed.length).map
    (fun q => I.label (D.job a).1 ((D.job a).2.fixed.get q)))=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro m
    obtain ⟨i,_,e⟩ := List.mem_map.mp m
    exact ⟨_,List.get_mem _ i,e⟩
  · rintro ⟨p,m,e⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩

noncomputable def GuestHits (i : Fin g) (x : Fin v) :=
  (List.finRange D.jobs.length).filter fun a =>
    atomDeficitMask I.templates (.inl i) a && atomDeficitMask I.templates (.inr x) a

theorem guest_witness {i x a} (m : a∈I.GuestHits i x) :
    ∃ A : OriginalAtom (F i) K,D.job a=⟨i,A⟩ ∧ ∃ p∈A.fixed,I.label i p=x := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
  have e : (D.job a).1=i := of_decide_eq_true l
  subst i
  exact ⟨_,rfl,I.fixed_iff.mp r⟩

theorem incidence {i x} {p} (a : p∈(D i).anchors) (e : I.label i p=x) :
    (I.GuestHits i x).length ≤ (F i).graph.degree p := by
  let ns := Decomp.vertices (fun z => (F i).graph.Adj p z)
  refine Nat.le_trans ?_ (Decomp.neighbors_le_degree (F i).graph p ns (Decomp.nd _)
    (fun _ m => Decomp.mem_vertices.mp m))
  refine Decomp.inject_bound ((List.nodup_finRange _).filter _) ns
    (fun j z => ∃ A : OriginalAtom (F i) K, D.job j=⟨i,A⟩ ∧ z∈A.free) ?_ ?_
  · intro j jm
    obtain ⟨A,t,q,u,r⟩ := I.guest_witness jm
    have eq := I.inj i p a q ((I.valid i).boundaryRole _ (D.job_assigned t) _ u) (e.trans r.symm)
    subst q
    obtain ⟨z,m,w⟩ := A.contact p u
    exact ⟨z,Decomp.mem_vertices.mpr w,A,t,m⟩
  · rintro j _ k _ z _ ⟨A,s,m⟩ ⟨B,t,n⟩
    have eq := (I.valid i).freeUnique _ (D.job_assigned s) _ (D.job_assigned t) z m n
    subst B
    exact Decomp.get_inj (D.jobs_distinct I.valid) (s.trans t.symm)

theorem guest_cap {t} (cap : D.NonhubCap t) (i) (x) :
    count (List.finRange D.jobs.length)
      (fun a => atomDeficitMask I.templates (.inl i) a && atomDeficitMask I.templates (.inr x) a) ≤ t := by
  change (I.GuestHits i x).length≤t
  by_cases e : I.GuestHits i x=[]
  · rw [e]
    exact Nat.zero_le _
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨A,s,p,n,r⟩ := I.guest_witness m
  have j := D.job_assigned s
  have b := (I.valid i).boundaryRole A j p n
  exact Nat.le_trans (I.incidence b r) (cap _ _ (AnchorTopology.fixed_no_hub (I.valid i) j n))

def recorded (L : List (AnchorPair F × Edge v)) (b : AnchorPair F) : Prop :=
  ∃ e,(b,e)∈L ∧ e.val=Orientation.name (I.label b.1 b.2.2,I.label b.1 b.2.1)

def Hits (x y : Fin v) (e : Edge v) :=
  decide ((x=e.low ∧ y=e.high) ∨ (x=e.high ∧ y=e.low))

theorem hits_of_name {x y : Fin v} {e : Edge v}
    (n : e.val=Orientation.name (x,y)) : Hits x y e=true := by
  apply decide_eq_true
  unfold Orientation.name at n
  split at n
  · exact .inl ⟨(congrArg Prod.fst n).symm,(congrArg Prod.snd n).symm⟩
  · exact .inr ⟨(congrArg Prod.snd n).symm,(congrArg Prod.fst n).symm⟩

theorem hits_symm {x y : Fin v} {e : Edge v} (m : Hits x y e=true) : Hits y x e=true := by
  rcases of_decide_eq_true m with ⟨u,w⟩|⟨u,w⟩
  exact decide_eq_true (.inr ⟨w,u⟩)
  exact decide_eq_true (.inl ⟨w,u⟩)

/-- Count equality, allowing repetitions of the same physical pair. -/
theorem hit_count {x y : Fin v} (L : List (AnchorPair F × Edge v)) :
    (L.filter (fun z => Hits x y z.2)).length =
      labelMultiplicity (oldNeighbors (L.map Prod.snd) x) y := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨b,e⟩ := z
    have d := e.low_ne_high
    unfold labelMultiplicity oldNeighbors at *
    by_cases a : x=e.low
    · subst x
      by_cases k : y=e.high
      · subst y
        simpa [Hits,d] using ih
      · simpa [Hits,d,k,Ne.symm k] using ih
    · by_cases c : x=e.high
      · subst x
        by_cases l : y=e.low
        · subst y
          simpa [Hits,d.symm] using ih
        · simpa [Hits,d.symm,l,Ne.symm l] using ih
      · simpa [Hits,a,c] using ih

theorem charges {x y : Fin v} (ne : x≠y) (L : List (AnchorPair F × Edge v))
    (cover : ∀ b,D.IsBridge b→I.recorded L b) :
    count (List.finRange D.jobs.length) (fun a =>
      atomDeficitMask I.templates (.inr x) a && atomDeficitMask I.templates (.inr y) a) ≤
      labelMultiplicity (oldNeighbors (L.map Prod.snd) x) y := by
  rw [←hit_count (x:=x) (y:=y) L]
  refine Decomp.inject_bound ((List.nodup_finRange _).filter _) _
    (fun a z => D.IsBridge z.1 ∧ D.owns a z.1) ?_ ?_
  · intro a m
    obtain ⟨f,h⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
    obtain ⟨p,u,eq⟩ := I.fixed_iff.mp f
    obtain ⟨q,w,eq'⟩ := I.fixed_iff.mp h
    have pq : p≠q := fun m => ne (eq.symm.trans ((congrArg _ m).trans eq'))
    obtain ⟨b,k,t,s⟩ := D.two_ports I.valid a u w pq
    obtain ⟨e,l,n⟩ := cover b k
    refine ⟨(b,e),List.mem_filter.mpr ⟨l,?_⟩,k,t⟩
    rcases s with rfl|rfl
    · rw [←eq,←eq']
      exact hits_symm (hits_of_name n)
    · rw [←eq,←eq']
      exact hits_of_name n
  · intro a _ c _ z _ m n
    exact D.bridge_injection I.valid m.1 m.2 n.2

theorem bulk_cap {t} (cap : D.NonhubCap t) (L : List (AnchorPair F × Edge v))
    (cover : ∀ b,D.IsBridge b→I.recorded L b)
    (load : ∀ x y,x≠y→labelMultiplicity (oldNeighbors (L.map Prod.snd) x) y≤t) :
    BulkBoundaryCap I.templates t :=
  ⟨I.guest_cap cap,fun x y ne => Nat.le_trans (I.charges ne L cover) (load x y ne)⟩

end Installed

def linkBlock (i : Fin g) (a : Fin (F i).order) (L : List (Fin (F i).order))
    (label : Fin (F i).order→Fin v) (y : Fin v) (ne : ∀ x∈L.map label,x≠y) :
    List (AnchorPair F × Edge v) :=
  L.attach.map fun p =>
    (⟨i,(a,p.val)⟩,Edge.ofDistinct (label p.val) y (ne _ (List.mem_map.mpr ⟨_,p.property,rfl⟩)))

private theorem map_val_inj {α : Type} {P : α→Prop} {L H : List {x // P x}}
    (eq : L.map Subtype.val = H.map Subtype.val) : L=H := by
  induction L generalizing H with
  | nil => cases H <;> simp_all
  | cons x L ih =>
    cases H with
    | nil => cases eq
    | cons h H =>
      obtain ⟨e,r⟩ := List.cons.inj eq
      rw [show x=h from Subtype.ext e,ih r]

theorem linkBlock_payment (i : Fin g) (a : Fin (F i).order) (L : List (Fin (F i).order))
    (label : Fin (F i).order→Fin v) (y : Fin v) (ne : ∀ x∈L.map label,x≠y) :
    (linkBlock i a L label y ne).map Prod.snd=edgesAtAnchor (L.map label) y ne := by
  let f : {p // p∈L}→{x // x∈L.map label} :=
    fun p => ⟨_,List.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
  have r : (L.map label).attach=L.attach.map f := by
    apply map_val_inj
    rw [List.attach_map_subtype_val,List.map_map]
    change L.map label=L.attach.map (label ∘ Subtype.val)
    rw [←List.map_map,List.attach_map_subtype_val]
  rw [linkBlock,List.map_map,edgesAtAnchor,r,List.map_map]
  rfl

theorem Installed.linkBlock_exact (I : D.Installed v)
    (i : Fin g) (a : Fin (F i).order) (L : List (Fin (F i).order))
    (label : Fin (F i).order→Fin v) (y : Fin v) (ne : ∀ x∈L.map label,x≠y)
    (now : I.label i a=y) (past : ∀ p∈L,I.label i p=label p) {p} (m : p∈L) :
    I.recorded (linkBlock i a L label y ne) ⟨i,(a,p)⟩ := by
  let n := ne _ (List.mem_map.mpr ⟨p,m,rfl⟩)
  refine ⟨Edge.ofDistinct (label p) y n,
    List.mem_map.mpr ⟨⟨p,m⟩,List.mem_attach _ _,rfl⟩,?_⟩
  change _=Orientation.name (I.label i p,I.label i a)
  rw [Leaf.name_ofDistinct,now,past _ m]


/-- A site of the immutable activation schedule. This type does not
depend on a topology, order or assignment. -/
abbrev Site (F : Family g) := (i : Fin g) × Fin (F i).order

def allNew (W : List (Site F)) : Prop :=
  ∀ i,∀ a∈(D i).newOrder,(⟨i,a⟩ : Site F)∈W

namespace Installed
variable {D} (I : D.Installed v)

/-- The earlier endpoint is distinct from the current one, both
on original IDs and on the actual installed labels. -/
theorem step_fresh (a : Site F) :
    ∀ x∈((D a.1).earlier a.2).map (I.label a.1),x≠I.label a.1 a.2 := by
  intro x hx
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
  have good := I.valid a.1
  have ne := AnchorTopology.earlier_irreflexive good m
  have old : p∈(D a.1).anchors := by
    rcases good.earlier_prior _ m with o|⟨n,_⟩
    · exact List.mem_append_left _ o
    · exact List.mem_append_right _ n
  have fresh : a.2∈(D a.1).anchors := by
    apply List.mem_append_right
    rcases List.mem_append.mp m with d|b
    · exact ((good.directExact _ _).mp d).1
    · exact ((good.bridgeExact _ _).mp b).1
  exact fun eq => ne (I.inj a.1 p old a.2 fresh eq)

def entries (a : Site F) :=
  linkBlock a.1 a.2 ((D a.1).earlier a.2) (I.label a.1) (I.label a.1 a.2) (I.step_fresh a)

def physical (a : Site F) :=
  edgesAtAnchor (((D a.1).earlier a.2).map (I.label a.1)) (I.label a.1 a.2) (I.step_fresh a)

theorem entries_pay (a : Site F) : (I.entries a).map Prod.snd=I.physical a :=
  linkBlock_payment _ _ _ _ _ _

theorem entry_cover {b} (m : D.IsBridge b) :
    I.recorded (I.entries ⟨b.1,b.2.1⟩) b :=
  I.linkBlock_exact D _ _ _ _ _ _ rfl (fun _ _ => rfl) (List.mem_append_right _ m.2)

theorem entries_cover {W} (all : D.allNew W) (b) (m : D.IsBridge b) :
    I.recorded (W.flatMap I.entries) b := by
  obtain ⟨e,u,w⟩ := I.entry_cover m
  exact ⟨e,List.mem_flatMap.mpr ⟨_,all _ _ m.1,u⟩,w⟩

theorem history (W : List (Site F)) :
    (W.flatMap I.entries).map Prod.snd=W.flatMap I.physical := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    rw [List.flatMap_cons,List.map_append,ih,I.entries_pay,List.flatMap_cons]

theorem physical_tail (W : List (Site F)) (a : Site F) :
    (W++[a]).flatMap I.physical=W.flatMap I.physical++I.physical a := by
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- Externally supplied chronology is allowed, including interleaved
guest orders. Bound exactly the list of all new-anchor link shots. -/
theorem cap_of_schedule {t} (cap : D.NonhubCap t)
    (W : List (Site F)) (all : D.allNew W)
    (load : ∀ x y,x≠y→labelMultiplicity (oldNeighbors (W.flatMap I.physical) x) y≤t) :
    BulkBoundaryCap I.templates t := by
  apply I.bulk_cap cap _ (I.entries_cover all)
  rwa [I.history]

end Installed

end AtomDecomposition
end BHPT.AtomPrep
