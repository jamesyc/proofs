module
public import BHPT.AtomDecompNroles

@[expose] public section

/-! A common source ledger for S and recropped P. It is strictly
weaker than Sound: there is no post-crop coverage assertion for
deleted path vertices. All prices refer to real original names. -/
namespace BHPT.AtomPrep
open Decomp

namespace AtomDecomposition
variable {g K w N : Nat} {F : Family g} (D : AtomDecomposition F K)

structure Costed (D : AtomDecomposition F K) (w N : Nat) (L : Fin g→Nat) : Prop where
  jobs : D.jobs.Nodup
  unique : ∀ i,∀ A∈(D i).atoms,∀ B∈(D i).atoms,∀ x∈A.free,x∈B.free→A=B
  interior : ∀ i,∀ A∈(D i).atoms,∀ x∈A.free,(F i).graph.degree x≤L i
  active : ∀ i,∀ A∈(D i).atoms,∀ p∈A.fixed,p∈(D i).anchors ∧ p∉(D i).hubs
  anchors : ∀ i,(D i).anchors.Nodup
  previous : ∀ i,∀ a,∀ x∈(D i).earlier a,x∈(D i).anchors
  short : ∀ i,∀ a,((D i).earlier a).length≤2
  one : ∀ i,1≤L i
  primary : ∀ i,16*w*(K*(D i).exceptionalCharge)≤N
  secondary : ∀ i,4*w*(L i*(D i).linkCount)≤N

def here (i : Fin g) (a : Fin D.jobs.length) := (D.job a).1=i

noncomputable def chamber (i : Fin g) (a : Fin D.jobs.length) : List (Fin (F i).order) :=
  if h : (D.job a).1=i then h ▸ (D.job a).2.free else []

noncomputable def gates (i : Fin g) (a : Fin D.jobs.length) : List (Fin (F i).order) :=
  if h : (D.job a).1=i then h ▸ (D.job a).2.fixed else []

theorem within {i a} (e : D.here i a) : ∃ A,D.job a=⟨i,A⟩ := by
  unfold here at e
  subst i
  exact ⟨_,rfl⟩

theorem chamber_eq {i a} {A : OriginalAtom (F i) K} (e : D.job a=⟨i,A⟩) :
    D.chamber i a=A.free := by unfold chamber; rw [e,dite_eq_left rfl]

theorem gates_eq {i a} {A : OriginalAtom (F i) K} (e : D.job a=⟨i,A⟩) :
    D.gates i a=A.fixed := by unfold gates; rw [e,dite_eq_left rfl]

theorem gates_at {i a p} (m : p∈D.gates i a) :
    ∃ A,D.job a=⟨i,A⟩ ∧ p∈A.fixed := by
  by_cases h : D.here i a
  · obtain ⟨A,e⟩ := D.within h
    exact ⟨A,e,(D.gates_eq e) ▸ m⟩
  · unfold here at h
    rw [gates,dite_eq_right h] at m
    cases m

theorem gates_two (i a) : (D.gates i a).length≤2 := by
  by_cases h : D.here i a
  · obtain ⟨A,e⟩ := D.within h
    rw [D.gates_eq e]
    exact A.boundary
  · unfold here at h
    rw [gates,dite_eq_right h]
    simp

theorem gates_nodup (i a) : (D.gates i a).Nodup := by
  by_cases h : D.here i a
  · obtain ⟨A,e⟩ := D.within h
    rw [D.gates_eq e]
    exact A.fixedDistinct
  · unfold here at h
    rw [gates,dite_eq_right h]
    simp

namespace Costed
variable {D} {L : Fin g→Nat} (B : D.Costed w N L)
include B

theorem anchor {i a p} (m : p∈D.gates i a) : p∈(D i).anchors ∧ p∉(D i).hubs := by
  obtain ⟨A,e,hp⟩ := D.gates_at m
  exact B.active i A (D.job_assigned e) p hp

theorem identify {i a b x} (ha : D.here i a) (hb : D.here i b)
    (xa : x∈D.chamber i a) (xb : x∈D.chamber i b) : a=b := by
  obtain ⟨A,e⟩ := D.within ha
  obtain ⟨U,c⟩ := D.within hb
  rw [D.chamber_eq e] at xa
  rw [D.chamber_eq c] at xb
  have eq := B.unique i A (D.job_assigned e) U (D.job_assigned c) x xa xb
  subst U
  exact get_inj B.jobs (e.trans c.symm)

/-- A fixed original label pays for at most its own original
degree, even if deleting interiors split its former job into many. -/
theorem gate_count (i) (p : Fin (F i).order) :
    (vertices fun a => p∈D.gates i a).length≤(F i).graph.degree p := by
  let H := vertices fun x => (F i).graph.Adj p x
  refine Nat.le_trans ?_ (neighbors_le_degree (F i).graph p H (nd _) (fun _ h => mem_vertices.mp h))
  apply inject_bound (nd _) _ (fun a x => x∈D.chamber i a)
  · intro a m
    obtain ⟨A,e,hp⟩ := D.gates_at ((mem_vertices (P:=fun a => p∈D.gates i a)).mp m)
    obtain ⟨x,u,v⟩ := A.contact p hp
    exact ⟨x,mem_vertices.mpr v,(D.chamber_eq e).symm ▸ u⟩
  · intro a ma b mb x _ xa xb
    obtain ⟨_,e,_⟩ := D.gates_at ((mem_vertices (P:=fun a => p∈D.gates i a)).mp ma)
    obtain ⟨_,f,_⟩ := D.gates_at ((mem_vertices (P:=fun a => p∈D.gates i a)).mp mb)
    exact B.identify (i:=i) (a:=a) (b:=b) (congrArg Sigma.fst e) (congrArg Sigma.fst f) xa xb

theorem gate_pair {i a b p q} (ne : p≠q)
    (pa : p∈D.gates i a) (qa : q∈D.gates i a)
    (pb : p∈D.gates i b) (qb : q∈D.gates i b) : a=b := by
  obtain ⟨A,e,hp⟩ := D.gates_at pa
  obtain ⟨U,c,up⟩ := D.gates_at pb
  rw [D.gates_eq e] at qa
  rw [D.gates_eq c] at qb
  obtain ⟨r,x,u,_,f⟩ := A.path_through hp qa ne
  obtain ⟨s,y,z,_,t⟩ := U.path_through up qb ne
  have same := (F i).acyclic r s
  rw [f,t] at same
  exact B.identify (i:=i) (a:=a) (b:=b) (x:=x) (congrArg Sigma.fst e) (congrArg Sigma.fst c)
    ((D.chamber_eq e).symm ▸ u) ((D.chamber_eq c).symm ▸ ((List.cons.inj same).1.symm ▸ z))

end Costed
end AtomDecomposition

namespace Decomp.Stage
variable {g K w N l : Nat} {F : Family g} (S : Stage F K w l N)

theorem costed (C : S.Crops) (pos : 1≤l) :
    (S.result C).Costed w N (fun i => (S.plans i).lowCut) where
  jobs := (S.result C).jobs_distinct (S.sound C)
  unique i := (S.sound C i).freeUnique
  interior i _ m _ x := S.free_degree C i m x
  active i A m p h := ⟨(S.sound C i).boundaryRole A m p h,
    AnchorTopology.fixed_no_hub (S.sound C i) m h⟩
  anchors i := (S.sound C i).anchorsDistinct
  previous i _ _ h := (S.sound C i).previous h
  short i := (S.sound C i).earlierSmall
  one i := Nat.le_trans pos (S.priced i).ordinary
  primary i := (S.priced i).exceptional
  secondary i := (S.priced i).linksWeighted

end Decomp.Stage

namespace Parity.Program
open PathCase
variable {g K w l N : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l N) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))

theorem costed (pos : 1≤l) :
    (S.trim C high ok).body.Costed w N (fun i => (S.plans i).lowCut) where
  jobs := (S.trim C high ok).jobs_distinct
  unique i := ((S.trim C high ok).cuts i).jobs_unique
  interior i A m x u := by
    obtain ⟨B,r,t,_⟩ := ((S.trim C high ok).cuts i).refinement m
    exact (S.plans i).free_degree r (t u)
  active i A m p h := by
    obtain ⟨B,r,_,t⟩ := ((S.trim C high ok).cuts i).refinement m
    exact ⟨(S.sound i).boundaryRole B r p (t h),
      AnchorTopology.fixed_no_hub (S.sound i) r (t h)⟩
  anchors i := (S.sound i).anchorsDistinct
  previous i _ _ h := (S.sound i).previous h
  short i := (S.sound i).earlierSmall
  one i := Nat.le_trans pos (S.priced i).ordinary
  primary i := (S.priced i).exceptional
  secondary i := (S.priced i).linksWeighted

end Parity.Program
end BHPT.AtomPrep
