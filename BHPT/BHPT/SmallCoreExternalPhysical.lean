module
public import BHPT.SmallCoreExternalStock

@[expose] public section

namespace BHPT.SmallCore.Regular.Panel
open SafePairs BlockEligibility

variable {F : Family b} {δ : Rat} {B : SettledBlock F δ}

/-- Compile an actual physical edge list into reserve-layer requests.
Each requested edge has a chosen local tail and external head. The
returned panel pays exactly the given original host edges and does
not charge unrelated or unavailable entries of a chosen layer. -/
theorem of_physical (loc : Edge.Embedding b v) (heads : List (Fin v))
    (unique : heads.Nodup) (room : heads.length≤reserveSize (exactMean F))
    (E : List (Edge v)) (nd : E.Nodup)
    (sites : ∀ e∈E,∃ (i : Fin b) (h : Fin heads.length),
      (∀ j,heads.get h≠loc.toFun j) ∧
      e.val=Orientation.name (loc.toFun i,heads.get h)) :
    ∃ A : Panel B v,A.loc=loc ∧ A.heads=heads ∧ A.bill.spent.Perm E := by
  classical
  let key (e : {e // e∈E}) : Fin heads.length×Fin b :=
    let i := Classical.choose (sites e.val e.property)
    let h := Classical.choose (Classical.choose_spec (sites e.val e.property))
    (h,i)
  have prop (e : {e // e∈E}) :
      (∀ j,heads.get (key e).1≠loc.toFun j) ∧
      e.val.val=Orientation.name (loc.toFun (key e).2,heads.get (key e).1) :=
    Classical.choose_spec (Classical.choose_spec (sites e.val e.property))
  have inj (e f : {e // e∈E}) (eq : key e=key f) : e=f := by
    apply Subtype.ext
    apply Subtype.ext
    rw [(prop e).2,(prop f).2,eq]
  have valND : (E.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have subND : E.attach.Nodup := (List.pairwise_map.mp valND).imp
    (fun ne eq => ne (congrArg Subtype.val eq))
  let req := E.attach.map key
  let A : Panel B v :=
    ⟨loc,heads,unique,room,req,List.Pairwise.map _ (fun e f ne eq => ne (inj e f eq)) subND,
      fun r rm => by
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp rm
        exact (prop e).1⟩
  refine ⟨A,rfl,rfl,?_⟩
  apply (List.perm_ext_iff_of_nodup A.physical_once nd).mpr
  intro e
  constructor
  · intro em
    obtain ⟨u,_,eu⟩ := List.mem_map.mp em
    have um : A.index u∈A.requests := List.get_mem A.requests u
    obtain ⟨f,_,req⟩ := List.mem_map.mp um
    have eq : (A.bill.physical u).val=f.val.val := by
      rw [A.paid_edge,A.tail_at,(prop f).2]
      change Orientation.name (loc.toFun (A.index u).2,heads.get (A.index u).1)=_
      rw [←req]
    exact (Subtype.ext eq ▸ eu) ▸ f.property
  · intro em
    let f : {e // e∈E} := ⟨e,em⟩
    obtain ⟨u,eq⟩ := List.get_of_mem (show key f∈A.requests from
      List.mem_map.mpr ⟨f,List.mem_attach _ _,rfl⟩)
    refine List.mem_map.mpr ⟨u,List.mem_finRange _,Subtype.ext ?_⟩
    rw [A.paid_edge,A.tail_at,(prop f).2]
    change Orientation.name (loc.toFun (A.index u).2,heads.get (A.index u).1)=_
    have same : A.index u=key f := eq
    rw [same]

end BHPT.SmallCore.Regular.Panel
