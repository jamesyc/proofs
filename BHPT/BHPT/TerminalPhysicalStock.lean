module
public import BHPT.AtomDecompOwnership
public import BHPT.TerminalNativeTipBook
public import BHPT.AtomDecompMindex
public import BHPT.AtomBulkFinishDoorPlain

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold

open PinMerge Binary Coins Nibble
variable {v g K : Nat} {F : Family g} {U D : AtomDecomposition F K}
variable (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (O : ActualHubAllocation X.hub (X.actualPinPool Z r))

/-- Every paid old skeleton or pin edge maps to an actual prior
source occurrence. It is not merely checked by cardinal subtraction. -/
theorem old_book_source_mem (same : D.Recrop U) {x : Leaf.Occurrence F × Edge v}
    (m : x∈X.oldBook O) :
    x.1∈D.prior ∧ x.2.val=AtomDecomposition.name (X.oldLabel O) x.1 := by
  have paid (x : Leaf.Occurrence F) (p : x∈Leaf.occurrences F)
      (a : x.2.low∈(U x.1).old) (b : x.2.high∈(U x.1).old) : x∈D.prior := by
    apply D.mem_prior.mpr
    unfold AtomDecomposition.Prior
    rw [same.anchors x.1]
    exact ⟨p,List.mem_append_left _ a,List.mem_append_left _ b⟩
  rcases List.mem_append.mp m with old|pin
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp old
    have h := X.skeleton_source_mem.mp e.property
    refine ⟨paid _ h.1 (List.mem_append_left _ h.2.1) (List.mem_append_left _ h.2.2),?_⟩
    rw [X.skeleton_install_name,AtomDecomposition.name,AtomDecomposition.name,
      X.label_keeps_scaffold O h.2.1,X.label_keeps_scaffold O h.2.2]
  · obtain ⟨h,_,p⟩ := List.mem_flatMap.mp pin
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨a,b⟩ := X.pin_source_old h j
    have adj := (((X.valid _).pinsExact _ _).mp (X.pin_of_mem h j)).2.2
    have touch : X.pinSource h j∈Leaf.occurrences F :=
      Leaf.occurs_iff.mpr (Graph.mem_edge_of_adj (Graph.adj_ne adj) adj)
    exact ⟨paid _ touch a b,X.pin_source_name O h j⟩

include O in
theorem old_book_le_prior (same : D.Recrop U) :
    X.skeletonEdges.length+(X.hub.map HubPlacement.pins).sum≤D.prior.length := by
  let L := X.oldBook O
  have np : (L.map Prod.snd).Nodup := by
    rw [X.old_book_pay O]
    exact X.old_edges_nd O
  have nd : (L.map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    refine (List.pairwise_map.mp np).imp_of_mem ?_
    intro a b ma mb neq e
    exact neq (Subtype.ext (((X.old_book_source_mem O same ma).2.trans
      (congrArg (AtomDecomposition.name (X.oldLabel O)) e)).trans (X.old_book_source_mem O same mb).2.symm))
  have h := nd.length_le_of_subset (l₂:=D.prior) (fun x m => by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact (X.old_book_source_mem O same mp).1)
  rw [List.length_map] at h
  have u := congrArg List.length (X.old_book_pay O)
  rw [List.length_map,oldEdges,List.length_append,O.physical_count] at u
  exact u ▸ h

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

open PinMerge Binary Coins Nibble PinColor
variable {v g K n : Nat} {F : Family g} {U D : AtomDecomposition F K} {R : D.Expansion}
variable {X : U.Scaffold v} {J : TipBook R X n}
variable {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)

noncomputable def normalCount (R : D.Expansion) : Nat :=
  Series (fun a => (R.table (fun _ _ => ⟨0,J.v0⟩) (fun _ _ => true) (fun _ => true) a).graph.edges.length)

omit T in
theorem normal_count_table (label : (i : Fin g)→Fin (F i).order→Fin v)
    (slots : Fin g→Fin v→Bool) (edges : Edge v→Bool) :
    normalCount (J:=J) R = Series (fun a => (R.table label slots edges a).graph.edges.length) := rfl

omit T in
theorem native_edge_inventory (I : D.Installed v) :
    D.prior.length+normalCount (J:=J) R+D.idList.length=totalEdges F := by
  have count := I.original_edge_count
  have row (a : Fin D.jobs.length) :
      (R.table (fun _ _ => ⟨0,J.v0⟩) (fun _ _=>true) (fun _=>true) a).graph.edges.length=
        (I.templates a).graph.edges.length := by
    have eq := ((R.origin a).all_internal).length_eq
    change ((D.job a).2.graph.edges.map (Edge.map (R.origin a).embedding)).length=
      (R.origin a).sorted.graph.edges.length at eq
    erw [List.length_map] at eq
    exact eq.symm
  unfold normalCount
  change D.prior.length+Series _+D.idList.length=_
  simp only [row]
  rw [D.idList_length J.sound]
  exact count

include T in
/-- On the actual native cuts the full graph inventory already pays
every old physical edge and every terminal tip. Dropping secondary
or boundary roles can only improve the leading-pressure bound. -/
theorem ordinary_stock (I : D.Installed v) (fit : Fits n F)
    {Z r} (O : ActualHubAllocation X.hub (X.actualPinPool Z r)) :
    (normalCount (J:=J) R:Rat)+(X.skeletonEdges.length:Rat) ≤
      (C.stock-C.leaf)*(n:Rat)*(v:Rat) := by
  have used := X.old_book_le_prior O J.same
  have all := native_edge_inventory (J:=J) I
  have room := fit.2
  rw [hostBudget,←show v=hostOrder n from J.order] at room
  have whole : normalCount (J:=J) R+X.skeletonEdges.length+(X.hub.map HubPlacement.pins).sum+D.idList.length≤n*v := by omega
  have count := Rat.natCast_le_natCast.mpr whole
  simp only [Rat.natCast_add,Rat.natCast_mul] at count
  rw [T.amount] at count
  let U := ((X.hub.map HubPlacement.pins).sum:Rat)
  have N := Rat.mul_inv_cancel (n:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.n0))
  have V := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have e : C.stock*(n:Rat)*(v:Rat)=(n:Rat)*(v:Rat)-U := by
    rw [T.stock]
    change (1-(v:Rat)⁻¹*((n:Rat)⁻¹*U))*(n:Rat)*(v:Rat)=_
    have p : (v:Rat)⁻¹*((n:Rat)⁻¹*U)*(n:Rat)*(v:Rat)=U := by
      calc
        _ = ((n:Rat)*(n:Rat)⁻¹)*((v:Rat)*(v:Rat)⁻¹)*U := by grind
        _ = _ := by rw [N,V,Rat.one_mul,Rat.one_mul]
    grind
  change _+U+_≤_ at count
  grind

/-- Leading normalized physical mass for the literal native paint.
One factor is shared by both endpoint orientations. The full
`ε/(stock-leaf+ε)` margin is available to pay measured errors. -/
theorem leading_physical_headroom (I : D.Installed v) (fit : Fits n F)
    {Z r} (O : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (f : Edge v) :
    let x := C.stock-C.leaf
    let M := (normalCount (J:=J) R:Rat)
    let P := T.colors.bulkPaint t scale protect
    edgeFactor P st σ SColorScale.ink.ordinaryEdge f.low f.high*
      (2*M*T.colors.ideal f.low f.high) ≤ (v:Rat)^2*(1-C.ε/(x+C.ε)) := by
  intro x M P
  have x0 : 0≤x := by have h := C.leaf_le; change 0≤C.stock-C.leaf; grind
  have u := T.ordinary_stock I fit O
  have M0 : 0≤M := Rat.natCast_nonneg
  have cap : M≤x*(n:Rat)*(v:Rat) := Rat.le_trans (by
    have p : 0≤(X.skeletonEdges.length:Rat) := Rat.natCast_nonneg
    grind) u
  have vN : 2*(n:Rat)≤(v:Rat) := by
    have p := Rat.natCast_le_natCast.mpr (show 2*n≤v by rw [J.order]; omega)
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using p
  have vQ := Rat.mul_le_mul_of_nonneg_right vN
    (Rat.mul_nonneg x0 (Rat.natCast_nonneg (a:=v)))
  have vM : 2*M≤(v:Rat)^2*x := by
    rw [Rat.pow_succ,Rat.pow_one]
    have p := Rat.mul_le_mul_of_nonneg_left cap (by decide : (0:Rat)≤2)
    grind
  let q := T.colors.ideal f.low f.high
  let d := x+C.ε
  have q0 : 0<q := by
    have a := T.colors.ideal_floor f.low f.high
    have b := C.δ0
    change C.δ≤q at a
    grind
  have d0 : 0<d := by change 0<x+C.ε; have p := C.ε0; grind
  have cr : P.density (physicalPort f,SColorScale.ink.ordinaryEdge)=d*q := by
    rw [show P=T.colors.bulkPaint t scale protect from rfl,T.colors.exact_color_density,T.colors.physical_colors]
    rfl
  rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,f.canonical_low_high,rawFactor,cr,Rat.div_def]
  have a := (finite_color_term_unit P.stock st (physicalPort f,SColorScale.ink.ordinaryEdge) σ).2
  have w := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos d0 q0)))
  rw [Rat.one_mul] at w
  have Q : 0≤2*M*q := Rat.mul_nonneg (Rat.mul_nonneg (by decide) M0) (Rat.le_of_lt q0)
  have upper := Rat.mul_le_mul_of_nonneg_right w Q
  refine Rat.le_trans upper ?_
  have r : (d*q)⁻¹*(2*M*q)=(2*M)*d⁻¹ := by
    have qr := Rat.inv_mul_cancel q (Rat.ne_of_gt q0)
    rw [Rat.inv_mul_rev]
    grind
  rw [r]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right vM (Rat.le_of_lt (Rat.inv_pos.mpr d0)))
  have p : 1-C.ε/d=x*d⁻¹ := by
    have inv := Rat.mul_inv_cancel d (Rat.ne_of_gt d0)
    change (x+C.ε)*d⁻¹=1 at inv
    simp only [Rat.div_def]
    grind
  change (v:Rat)^2*x*d⁻¹≤(v:Rat)^2*(1-C.ε/d)
  rw [p,Rat.mul_assoc]
  exact Rat.le_refl

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
