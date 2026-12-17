module
public import BHPT.SmallCoreTerminalAssemble

@[expose] public section

/-! Produce the first-stage tile partition from the native reserve,
before the second stage. Colors are chosen on the original ticket IDs. -/
namespace BHPT.SmallCore.BipartiteCopies
open Prescribed

variable {b p : Nat} (G : BipartiteCopies b b p)

theorem nested_restrict_degree (A : List (Fin p)) (S : List (Fin A.length)) :
    (∀ x,(G.restrict (S.map A.get)).leftDegree x=((G.restrict A).restrict S).leftDegree x) ∧
    (∀ x,(G.restrict (S.map A.get)).rightDegree x=((G.restrict A).restrict S).rightDegree x) := by
  constructor
  · intro x
    rw [G.restrict_left,(G.restrict A).restrict_left,mapped_bucket]
    rfl
  · intro x
    rw [G.restrict_right,(G.restrict A).restrict_right,mapped_bucket]
    rfl

structure FirstRowsData (G : BipartiteCopies b b p) (k d colors floor : Nat)
    (R : G.Reserve k) (partners : List (Fin l)) (bill : Fin l→Nat) : Prop where
  total : mass partners bill=(R.first d).length
  left : ∀ x,(G.restrict (R.first d)).leftDegree x≤colors
  right : ∀ x,(G.restrict (R.first d)).rightDegree x≤colors
  nearly : colors*floor+colors≤(R.first d).length

theorem author_tiles {k l d colors floor : Nat} (R : G.Reserve k)
    (partners : List (Fin l)) (bill share : Fin l→Nat) (L : Fin l→Fin b→Fin b→Prop)
    (distinct : partners.Nodup) (data : FirstRowsData G k d colors floor R partners bill)
    (paint : ∀ j∈partners,∀ ids : List (Fin p),ids.length=bill j→
      (∀ x,(G.restrict ids).leftDegree x*floor≤bill j+2*floor)→
      (∀ x,(G.restrict ids).rightDegree x*floor≤bill j+2*floor)→
      ∃ C : Paint ((G.restrict ids).swapSides) (L j),
        ∀ y,(secondHeads (L j) C y).length=share j) :
    ∃ T : ∀ j,j∈partners→FirstTile G (L j) (share j),
      ((partners.attach.map (fun j => (T j.1 j.2).ids)).flatten).Perm (R.first d) := by
  classical
  obtain ⟨PL,all,partition,bounds⟩ :=
    R.author_first d colors floor partners bill data.total data.left data.right data.nearly
  have strong q (qm : q∈PL) :=
    let input := q.2.map (R.first d).get
    let both := G.nested_restrict_degree (R.first d) q.2
    let a := bounds q qm
    paint q.1 (all ▸ List.mem_map.mpr ⟨q,qm,rfl⟩) input
      ((List.length_map ..).trans a.1)
      (fun x => (both.1 x).symm ▸ a.2.1 x)
      (fun y => (both.2 y).symm ▸ a.2.2 y)
  let take (j : Fin l) (jm : j∈partners) := Classical.choose
    (List.mem_map.mp (all.symm ▸ jm) : ∃ q ∈ PL,q.1=j)
  have tm (j : Fin l) (jm : j∈partners) : take j jm∈PL :=
    (Classical.choose_spec (List.mem_map.mp (all.symm ▸ jm) : ∃ q ∈ PL,q.1=j)).1
  have tj (j : Fin l) (jm : j∈partners) : (take j jm).1=j :=
    (Classical.choose_spec (List.mem_map.mp (all.symm ▸ jm) : ∃ q ∈ PL,q.1=j)).2
  let make (q : Fin l×List (Fin (R.first d).length)) (qm : q∈PL) :
      FirstTile G (L q.1) (share q.1) :=
    ⟨q.2.map (R.first d).get,Classical.choose (strong q qm),Classical.choose_spec (strong q qm)⟩
  let tile (j : Fin l) (jm : j∈partners) : FirstTile G (L j) (share j) :=
    tj j jm ▸ make (take j jm) (tm j jm)
  have tileIDs j jm : (tile j jm).ids=(take j jm).2.map (R.first d).get := by
    unfold tile
    have castIDs {a b : Fin l} (h : a=b) (T : FirstTile G (L a) (share a)) :
        (h ▸ T : FirstTile G (L b) (share b)).ids=T.ids := by
      cases h
      rfl
    exact castIDs (tj j jm) (make (take j jm) (tm j jm))
  have nd : (PL.map Prod.fst).Nodup := all ▸ distinct
  have oneToOne {q r} (qm : q∈PL) (rm : r∈PL) (eq : q.1=r.1) : q=r :=
    Binary.eq_of_nodup_key _ _ nd qm rm eq
  let chosen := partners.attach.map (fun j => take j.1 j.2)
  have valid : ∀ q∈chosen,q∈PL := by
    intro q h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact tm j.1 j.2
  have unique : chosen.Nodup := by
    apply List.pairwise_map.mpr
    have att : ((partners.attach).map Subtype.val).Nodup :=
      (List.attach_map_subtype_val partners).symm ▸ distinct
    apply (List.pairwise_map.mp att).imp
    intro j k ne eq
    exact ne ((tj j.1 j.2).symm.trans ((congrArg Prod.fst eq).trans (tj k.1 k.2)))
  have PLnd : PL.Nodup := List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg Prod.fst eq)) nd
  have chosenPerm : chosen.Perm PL := (List.perm_ext_iff_of_nodup unique PLnd).mpr (by
    intro q
    refine ⟨valid q,?_⟩
    intro qm
    have j : q.1∈partners := all ▸ List.mem_map.mpr ⟨q,qm,rfl⟩
    exact List.mem_map.mpr ⟨⟨q.1,j⟩,List.mem_attach _ _,oneToOne (tm _ j) qm (tj _ j)⟩)
  refine ⟨tile,?_⟩
  have eq : (partners.attach.map (fun j => (tile j.1 j.2).ids))=
      chosen.map (fun q => q.2.map (R.first d).get) := by
    change _=(partners.attach.map _).map _
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => tileIDs j.1 j.2)
  rw [eq]
  exact ((chosenPerm.map (fun q => q.2.map (R.first d).get)).flatten).trans partition

end BHPT.SmallCore.BipartiteCopies
