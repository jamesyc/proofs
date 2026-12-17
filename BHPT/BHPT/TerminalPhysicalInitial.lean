module
public import BHPT.TerminalPhysicalHost
public import BHPT.TerminalScaffoldWeightPlace
public import BHPT.AtomDecompStarget
public import BHPT.AtomPinSourceJoin

@[expose] public section

/-! # Physical host debit before the first new anchor

Match the exact original degree roster at the fixed skeleton, in its
actual temporal order. The only remaining random part of this initial
ledger is a weighted read at the paid pin injection. -/

namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition
variable {v g K l w : Nat} {F : Family g} (S : Stage F K w l v)
variable (X : S.uncut.Scaffold v) (hist : SkeletalHistory v g 1)

private theorem skel_sites :
    ((hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten).map HubPlacement.site=
      hist.map Prod.snd := by
  induction hist with
  | nil => rfl
  | cons a hist ih =>
    simp only [List.map_cons,List.flatten_cons,addSkeleton,List.cons_append,List.nil_append]
    simp only [addSkeleton] at ih ⊢
    exact congrArg (List.cons a.2) ih

private theorem degree_bill_label
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (k : Nat) (hk : k<S.uncut.nonhubSites.length) (hp : k<hist.length) :
    let a := S.uncut.nonhubSites[k]
    X.label a.1 a.2=hist[k].2 := by
  intro a
  have h : a∈S.uncut.nonhubSites := List.getElem_mem ..
  have nd : S.uncut.nonhubSites.Nodup := by
    apply S.uncut.gather_sites_nd
    intro i
    exact List.Pairwise.filter _ (List.nodup_append.mp ((X.valid i).old_nodup _)).1
  have cnt : Alignment.index (L:=S.uncut.nonhubSites) ⟨a,h⟩=⟨k,hk⟩ :=
    Fin.ext (nd.idxOf_getElem _ hk)
  have ord : X.skel.reverse.map HubPlacement.site=hist.map Prod.snd := by
    rw [chron,List.reverse_reverse,skel_sites]
  have p := List.getElem_of_eq ord (i:=k) (by rw [List.length_map,←X.skel_len];exact hk)
  rw [List.getElem_map,List.getElem_map] at p
  apply Eq.trans (X.label_nonhub (S.uncut.nonhub_sites_mem.mp h))
  change (X.nonhubAt ⟨a,h⟩).site=hist[k].2
  unfold Scaffold.nonhubAt Alignment.take
  rw [cnt]
  exact p

theorem skeleton_degree_exact
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse) (z : Fin v) :
    K*X.oldPaid (nonhubDegrees S.uncut) [z] = labelMultiplicity (hist.charge 0) z := by
  unfold Scaffold.oldPaid labelMultiplicity SkeletalHistory.charge
  have eq := SmallCore.mass_scale S.uncut.nonhubSites K (fun s =>
    if X.label s.1 s.2∈[z] then sitePrice (nonhubDegrees S.uncut) s else 0)
  unfold SmallCore.mass at eq
  rw [←eq,List.countP_flatMap]
  apply congrArg List.sum
  unfold nonhubDegreeBills at bills
  have lengths : hist.length=S.uncut.nonhubSites.length := by
    simpa only [List.length_map] using congrArg List.length bills
  refine List.ext_getElem (by rw [List.length_map,List.length_map,lengths]) ?_
  intro k h h'
  have hk : k<S.uncut.nonhubSites.length := by rwa [List.length_map] at h
  have hp : k<hist.length := by rwa [List.length_map] at h'
  have first := List.getElem_of_eq bills (i:=k) (by rw [List.length_map];exact hp)
  rw [List.getElem_map,List.getElem_map] at first
  have q := S.degree_bill_label X hist chron k hk hp
  let a := S.uncut.nonhubSites[k]
  have nh : a.2∉(S.uncut a.1).hubs := of_decide_eq_true
    (List.mem_filter.mp (S.uncut.nonhub_sites_mem.mp (show a∈_ from List.getElem_mem ..))).2
  rw [List.getElem_map,List.getElem_map]
  change X.label a.1 a.2=hist[k].2 at q
  change hist[k].1=⟨a.1,fun _ => K*(F a.1).graph.degree a.2⟩ at first
  change K*(if X.label a.1 a.2∈[z] then sitePrice (nonhubDegrees S.uncut) a else 0)=
    (List.replicate (hist[k].1.weight 0) hist[k].2).countP _
  by_cases m : hist[k].2=z <;>
    simp [q,sitePrice,nonhubDegrees,nonhubWeights,nh,first,List.countP_replicate,m]

theorem skeleton_degree_bound (w0 : 0<w) (k0 : 0<K) (v0 : 0<v)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (cap : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1) (z : Fin v) :
    X.oldPaid (nonhubDegrees S.uncut) [z]≤8*v := by
  have b := cap z
  rw [←S.skeleton_degree_exact X hist bills chron z] at b
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ k0)
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul (a:=8),Rat.natCast_ofNat]
  have v1 : 1≤(v:Rat) := Rat.natCast_le_natCast.mpr (show 1≤v from v0)
  have w1 : 1≤(w:Rat) := Rat.natCast_le_natCast.mpr (show 1≤w from w0)
  have s : 7/(w:Rat)≤7 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr w0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr w0))]
    grind
  have e := Rat.mul_le_mul_of_nonneg_right s (Rat.natCast_nonneg (a:=v))
  grind

theorem nonhub_degrees_off : S.uncut.offHubs (nonhubDegrees S.uncut) := by
  intro i a m
  simp [nonhubDegrees,nonhubWeights,m]

variable (crop : S.Crops) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : FamilyAnchorState (S.result crop) v O E)
    (empty : ∀ i,(A.A i).1=0) (keep : X.extendsOld (B.allocation paid) A.label)

include empty keep in
theorem initial_degree_exact (z : Fin v) :
    A.measuredWeight (nonhubDegrees (S.result crop)) [z] =
      X.oldPaid (nonhubDegrees S.uncut) [z]+
      PinSample.fibreSum ((B.fixedScores (X.pinRow (nonhubDegrees S.uncut)) z).map Prod.snd) q := by
  rw [B.real_fixed_score paid]
  have recd := X.old_target (B.allocation paid) S.nonhub_degrees_off z
  unfold Scaffold.oldPaid
  simp only [List.mem_singleton]
  rw [←recd,measuredWeight,Orientation.series_map,Orientation.series_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [measuredRow,empty,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  change ((S.uncut i).old.map (fun a => if A.label i a∈[z] then nonhubDegrees S.uncut i a else 0)).sum=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a h
  simp only [keep i a h,List.mem_singleton,eq_comm]
end BHPT.AtomPrep.Decomp.Stage
