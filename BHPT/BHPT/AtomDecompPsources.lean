module
public import BHPT.AtomDecompOballs

@[expose] public section

/-! The names and earlier relations of a trial are fixed before any
delayed choice of S leaves or P requests. We use only inclusion of
the surviving free vertices and boundary labels; in particular no
bijection is postulated between the old and the new jobs. -/
namespace BHPT.AtomPrep
open Decomp
namespace AtomDecomposition
variable {g K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}

structure Recrop (D U : AtomDecomposition F K) : Prop where
  anchors : ∀ i,(D i).anchors=(U i).anchors
  direct : ∀ i,(D i).direct=(U i).direct
  bridge : ∀ i,(D i).bridge=(U i).bridge
  refine : ∀ i,∀ A∈(D i).atoms,∃ B∈(U i).atoms,A.free⊆B.free ∧ A.fixed⊆B.fixed

theorem Trim.recrop (C : U.Trim) : C.body.Recrop U where
  anchors _ := rfl
  direct _ := rfl
  bridge _ := rfl
  refine i _ m := (C.cuts i).refinement m

namespace Recrop
variable (H : D.Recrop U)
include H

theorem same_back (i s) : (D i).back s=(U i).back s := by
  cases s
  · exact H.direct i
  · exact H.bridge i
  · funext a
    unfold AnchorTopology.back AnchorTopology.earlier
    rw [H.direct i,H.bridge i]

theorem same_walk (i p) : (D i).follow p=(U i).follow p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    funext a
    rw [AnchorTopology.follow,AnchorTopology.follow,H.same_back,ih]

theorem onto_old {i a} (m : a∈D.atGuest i) :
    ∃ b∈U.atGuest i, D.chamber i a⊆U.chamber i b ∧ D.gates i a⊆U.gates i b := by
  obtain ⟨A,e⟩ := D.within (mem_vertices.mp m)
  obtain ⟨B,n,h,k⟩ := H.refine _ A (D.job_assigned e)
  obtain ⟨b,t⟩ := List.mem_iff_get.mp (U.jobs_mem.mpr n)
  have c : U.job b=⟨i,B⟩ := t
  refine ⟨b,mem_vertices.mpr (show (U.job b).1=i from congrArg Sigma.fst c),?_⟩
  rw [D.chamber_eq e,U.chamber_eq c,D.gates_eq e,U.gates_eq c]
  exact ⟨h,k⟩

end Recrop

/-- A single pre-crop job cannot split twice to the same side.
The proof uses the first physical edge from the original fixed
site and the fact that retained free sites have only one owner. -/
theorem Costed.same_gate {L} (B : D.Costed w N L) {i a c b z}
    (ma : z∈D.gates i a) (mc : z∈D.gates i c) (mb : z∈U.gates i b)
    (sa : D.chamber i a⊆U.chamber i b) (sc : D.chamber i c⊆U.chamber i b) :
    a=c := by
  obtain ⟨A,e,p⟩ := D.gates_at ma
  obtain ⟨C,d,q⟩ := D.gates_at mc
  obtain ⟨Y,t,r⟩ := U.gates_at mb
  obtain ⟨x,xa,xz⟩ := A.contact z p
  obtain ⟨y,yc,yz⟩ := C.contact z q
  rw [D.chamber_eq e,U.chamber_eq t] at sa
  rw [D.chamber_eq d,U.chamber_eq t] at sc
  have h := Y.single z r _ (sa xa) _ (sc yc) xz yz
  subst y
  exact B.identify (i:=i) (x:=x) (congrArg Sigma.fst e) (congrArg Sigma.fst d)
    ((D.chamber_eq e).symm ▸ xa) ((D.chamber_eq d).symm ▸ yc)

theorem Sound.with_costs (h : D.Sound) {L : Fin g→Nat}
    (one : ∀ i,1≤L i)
    (degree : ∀ i,∀ A∈(D i).atoms,∀ x∈A.free,(F i).graph.degree x≤L i)
    (pri : ∀ i,16*w*(K*(D i).exceptionalCharge)≤N)
    (sec : ∀ i,4*w*(L i*(D i).linkCount)≤N) :
    D.Costed w N L where
  jobs := D.jobs_distinct h
  unique i := (h i).freeUnique
  interior := degree
  active i A m p v := ⟨(h i).boundaryRole A m p v,AnchorTopology.fixed_no_hub (h i) m v⟩
  anchors i := (h i).anchorsDistinct
  previous i _ _ v := (h i).previous v
  short i := (h i).earlierSmall
  one := one
  primary := pri
  secondary := sec

end AtomDecomposition

namespace Decomp.Stage
variable {g K w l N : Nat} {F : Family g} (S : Stage F K w l N)

theorem recrop (C : S.Crops) : (S.result C).Recrop S.uncut where
  anchors _ := rfl
  direct _ := rfl
  bridge _ := rfl
  refine i _ m := by
    obtain ⟨B,n,q,rfl⟩ := (C i).origin m
    exact ⟨B,n,fun _ k => (((C i).mem_remaining B).mp k).1,fun _ k => k⟩

theorem uncut_costed (pos : 1≤l) :
    S.uncut.Costed w N (fun i => (S.plans i).lowCut) :=
  S.uncut_sound.with_costs (fun i => Nat.le_trans pos (S.priced i).ordinary)
    (fun i _ m _ h => (S.plans i).free_degree m h)
    (fun i => (S.priced i).exceptional) (fun i => (S.priced i).linksWeighted)

end Decomp.Stage

namespace Parity.Program
variable {g K w l N : Nat} {F : Family g} {W : Batch F} (S : Program W K w l N)

theorem uncut_costed (pos : 1≤l) :
    S.D.Costed w N (fun i => (S.plans i).lowCut) :=
  S.sound.with_costs (fun i => Nat.le_trans pos (S.priced i).ordinary)
    (fun i _ m _ h => (S.plans i).free_degree m h)
    (fun i => (S.priced i).exceptional) (fun i => (S.priced i).linksWeighted)

end Parity.Program
end BHPT.AtomPrep
