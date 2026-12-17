module
public import BHPT.SmallCoreSelectedAuxRestore
public import BHPT.SmallCoreSelectedAssistedInput

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
open Assisted
variable {T : Tree} {w : Nat} {H : Graph w} {old extra : List (Fin T.order)}
    {f : PartialEmbedding T.graph H old} {out : PartialEmbedding T.graph H (old++extra)}
    {arcs : DirectedSystem w} (P : PaidOriginal f arcs extra out)
    (keep : ∀ u∈old,out.image u=f.image u)

theorem paid_original_suffix_exact (loop : noLoops arcs) (nd : (orientedDebit arcs loop).Nodup) :
    (of_original P keep).bill.Perm (orientedDebit arcs loop) := by
  have fresh : ∀ e∈orientedDebit arcs loop,e∉f.payment (fun _=>true) := by
    intro e em oldHit
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp em
    have actual : a.val∈directed f P.rows := P.orientation ▸ a.property
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp actual
    have own := P.owner r rm
    have edge : (Edge.ofDistinct a.val.1 a.val.2 (loop a.val a.property)).val=
        Orientation.name (f.image r.1.1,r.2) :=
      (Leaf.name_ofDistinct _).trans (congrArg Orientation.name eq.symm)
    obtain ⟨_,_,y,ym,_,aty,_⟩ := f.payment_contact (fun _=>true)
      (List.mem_map.mpr ⟨_,oldHit,edge⟩)
    let z := y
    have zo : z∈old := ym
    have zr : f.image z=r.2 := aty
    have tExtra : r.1.2∈extra := P.extraExact.symm ▸ List.mem_map.mpr ⟨r,rm,rfl⟩
    have eq := out.injectiveOn (List.mem_append_left _ zo) (List.mem_append_right _ tExtra)
      ((keep z zo).trans (zr.trans (P.host r rm).symm))
    exact own.2.2 (eq ▸ zo)
  have full := P.exact_payment keep loop nd fresh
  have actual := payment_splice f out keep (fun _ h=>List.mem_append_left _ h)
  exact (List.perm_append_left_iff _).mp (actual.trans full.symm)

end BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
