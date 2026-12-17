module
public import BHPT.PathProgramCapacity
public import BHPT.PathCaseAOrigStart

@[expose] public section
namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge Coins Nibble AtomDecomposition FamilyAnchorState
variable {g K w l v : Nat} {F : Family g} {W : Batch F} (S : Program W K w l v)
    (X : S.D.Scaffold v) (hist : SkeletalHistory v g 2) (fees : ChargeRow W.family)

private theorem dual_sites :
    ((hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten).map HubPlacement.site=
      hist.map Prod.snd := by
  induction hist with
  | nil => rfl
  | cons a hist ih =>
    simp only [List.map_cons,List.flatten_cons,addSkeleton,List.cons_append,List.nil_append]
    simp only [addSkeleton] at ih ⊢
    exact congrArg (List.cons a.2) ih

private theorem dual_bill_label
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (k : Nat) (hk : k<S.D.nonhubSites.length) (hp : k<hist.length) :
    let a := S.D.nonhubSites[k]
    X.label a.1 a.2=hist[k].2 := by
  intro a
  have h : a∈S.D.nonhubSites := List.getElem_mem ..
  have nd : S.D.nonhubSites.Nodup := by
    apply S.D.gather_sites_nd
    intro i
    exact List.Pairwise.filter _ (List.nodup_append.mp ((X.valid i).old_nodup _)).1
  have cnt : Alignment.index (L:=S.D.nonhubSites) ⟨a,h⟩=⟨k,hk⟩ :=
    Fin.ext (nd.idxOf_getElem _ hk)
  have ord : X.skel.reverse.map HubPlacement.site=hist.map Prod.snd := by
    rw [chron,List.reverse_reverse,dual_sites]
  have p := List.getElem_of_eq ord (i:=k) (by rw [List.length_map,←X.skel_len];exact hk)
  rw [List.getElem_map,List.getElem_map] at p
  apply Eq.trans (X.label_nonhub (S.D.nonhub_sites_mem.mp h))
  change (X.nonhubAt ⟨a,h⟩).site=hist[k].2
  unfold Scaffold.nonhubAt Alignment.take
  rw [cnt]
  exact p

theorem path_read (j : Fin 2)
    (bills : hist.map Prod.fst=S.pathBills fees)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse) (z : Fin v) :
    X.oldPaid (if j=0 then (fun i x => K*(W.family i).graph.degree x) else fees) [z] =
      labelMultiplicity (hist.charge j) z := by
  unfold Scaffold.oldPaid labelMultiplicity SkeletalHistory.charge
  rw [List.countP_flatMap]
  apply congrArg List.sum
  unfold pathBills at bills
  have lengths : hist.length=S.D.nonhubSites.length := by
    simpa only [List.length_map] using congrArg List.length bills
  refine List.ext_getElem (by rw [List.length_map,List.length_map,lengths]) ?_
  intro k h h'
  have hk : k<S.D.nonhubSites.length := by rwa [List.length_map] at h
  have hp : k<hist.length := by rwa [List.length_map] at h'
  have first := List.getElem_of_eq bills (i:=k) (by rw [List.length_map];exact hp)
  rw [List.getElem_map,List.getElem_map] at first
  have q := S.dual_bill_label X hist chron k hk hp
  let a := S.D.nonhubSites[k]
  rw [List.getElem_map,List.getElem_map]
  change X.label a.1 a.2=hist[k].2 at q
  change hist[k].1=⟨a.1,fun j => if j=0 then K*(W.family a.1).graph.degree a.2 else sitePrice fees a⟩ at first
  change (if X.label a.1 a.2∈[z] then sitePrice (if j=0 then (fun i x => K*(W.family i).graph.degree x) else fees) a else 0)=
    (List.replicate (hist[k].1.weight j) hist[k].2).countP _
  by_cases m : hist[k].2=z <;> by_cases n : j=0 <;>
    simp [q,first,List.countP_replicate,m,n,sitePrice]


theorem path_charge (k0 : 0<K)
    (bills : hist.map Prod.fst=S.pathBills fees)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse) (z : Fin v) :
    X.oldPaid (anchorCharge S.D) [z] ≤ labelMultiplicity (hist.charge 0) z := by
  rw [←S.path_read X hist fees 0 bills chron z,ite_eq_left rfl]
  unfold Scaffold.oldPaid
  apply DegreeLedger.sum_map_le
  rintro ⟨i,a⟩ m
  have h : a∈(S.D i).skeleton := (List.mem_filter.mp (S.D.nonhub_sites_mem.mp m)).1
  have e : a∉(S.D i).newOrder := fun b => (S.sound i).new_not_old b (List.mem_append_left _ h)
  split
  · simp only [sitePrice,anchorCharge,ite_eq_right e,Nat.add_zero]
    exact Nat.le_trans ((S.sound i).link_degree_le _) (Nat.le_mul_of_pos_left _ k0)
  exact Nat.le_refl _

end BHPT.AtomPrep.Parity.Program
