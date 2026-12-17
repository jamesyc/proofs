module
public import BHPT.SmallCoreRegularPrimaryTips
public import BHPT.SmallCorePartial

@[expose] public section

/-! Grow an original partial embedding by exactly the assigned leaves.
A matching of names is not sufficient by itself: the caller must give
fresh host images, present edges, and an already planted root. -/
namespace BHPT.SmallCore

namespace PartialEmbedding
variable {G : Graph v} {H : Graph w} {old : List (Fin v)} (P : PartialEmbedding G H old)
variable {α : Type} (L : List α) (tip : α→Fin v) (head : α→Fin w) {root : Fin v}

theorem graft_only_parent
    (tipInj : ∀ {a b},a∈L→b∈L→tip a=tip b→a=b)
    (headInj : ∀ {a b},a∈L→b∈L→head a=head b→a=b)
    (rootOld : root∈old)
    (new : ∀ a∈L,tip a∉old)
    (free : ∀ a∈L,head a∉old.map P.image)
    (parent : ∀ a∈L,∀ z,G.Adj (tip a) z→z=root)
    (edges : ∀ a∈L,H.Adj (P.image root) (head a)) :
    ∃ Q : PartialEmbedding G H (old++L.map tip),
      (∀ z∈old,Q.image z=P.image z) ∧ (∀ a∈L,Q.image (tip a)=head a) := by
  classical
  let fresh (z : Fin v) := ∃ a∈L,tip a=z
  let out (z : Fin v) := if h : fresh z then head (Classical.choose h) else P.image z
  have keep (z : Fin v) (zo : z∈old) : out z=P.image z := by
    have no : ¬fresh z := by
      rintro ⟨a,am,eq⟩
      exact new a am (eq.symm ▸ zo)
    exact dite_eq_right no
  have arrive (a : α) (am : a∈L) : out (tip a)=head a := by
    have yes : fresh (tip a) := ⟨a,am,rfl⟩
    rw [show out (tip a)=head (Classical.choose yes) from dite_eq_left yes]
    have info := Classical.choose_spec yes
    rw [tipInj info.1 am info.2]
  refine ⟨⟨out,?_,?_⟩,keep,arrive⟩
  · intro x y xm ym eq
    rcases List.mem_append.mp xm with xo|xn <;> rcases List.mem_append.mp ym with yo|yn
    · exact P.injectiveOn xo yo ((keep x xo).symm.trans (eq.trans (keep y yo)))
    · obtain ⟨b,bm,rfl⟩ := List.mem_map.mp yn
      exact False.elim (free b bm (List.mem_map.mpr ⟨x,xo,((keep x xo).symm.trans
        (eq.trans (arrive b bm)))⟩))
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp xn
      exact False.elim (free a am (List.mem_map.mpr ⟨y,yo,((keep y yo).symm.trans
        (eq.symm.trans (arrive a am)))⟩))
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp xn
      obtain ⟨b,bm,rfl⟩ := List.mem_map.mp yn
      exact congrArg tip (headInj am bm ((arrive a am).symm.trans (eq.trans (arrive b bm))))
  · intro x y xm ym adj
    rcases List.mem_append.mp xm with xo|xn <;> rcases List.mem_append.mp ym with yo|yn
    · rw [keep x xo,keep y yo]
      exact P.adjacent xo yo adj
    · obtain ⟨b,bm,rfl⟩ := List.mem_map.mp yn
      have eq := parent b bm x (G.adj_symm adj)
      subst x
      rw [keep _ rootOld,arrive b bm]
      exact edges b bm
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp xn
      have eq := parent a am y adj
      subst y
      rw [keep _ rootOld,arrive a am]
      exact H.adj_symm (edges a am)
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp xn
      obtain ⟨b,bm,rfl⟩ := List.mem_map.mp yn
      exact False.elim (new b bm ((parent a am _ adj).symm ▸ rootOld))

end PartialEmbedding

namespace Regular.PrimaryTips
variable {F : Family g} {n m p : Nat} {x : Fin (m+1)} {A : PrimaryOwner F n m x}
  {heads : List (Fin (m+1+p))} (B : PrimaryTips A heads)
variable {H : Graph (m+1+p)} {old : List (Fin (F A.guest).order)}
  (P : PartialEmbedding (F A.guest).graph H old)

theorem realize (rootOld : A.root∈old) (rootAt : P.image A.root=Layout.activeHost p x)
    (tipFree : ∀ a,B.tip a∉old)
    (headFree : ∀ a : {y // y∈heads},a.val∉old.map P.image)
    (edgeFree : ∀ a : {y // y∈heads},H.Adj (Layout.activeHost p x) a.val) :
    ∃ Q : PartialEmbedding (F A.guest).graph H (old++heads.attach.map B.tip),
      (∀ z∈old,Q.image z=P.image z) ∧
      (∀ a : {y // y∈heads},Q.image (B.tip a)=a.val) := by
  obtain ⟨Q,keep,grow⟩ := P.graft_only_parent heads.attach B.tip Subtype.val
    (fun _ _ eq => B.distinct eq) (fun _ _ eq => Subtype.ext eq)
    rootOld (fun a _ => tipFree a) (fun a _ => headFree a)
    (fun a _ z => B.tip_only_parent a z)
    (fun a _ => rootAt.symm ▸ edgeFree a)
  exact ⟨Q,keep,fun a => grow a (List.mem_attach _ a)⟩

end Regular.PrimaryTips
end BHPT.SmallCore
