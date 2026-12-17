module
public import BHPT.TerminalSpendAtoms
public import BHPT.AtomOldPinBook
public import BHPT.AtomStockChooseS

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble
variable {v g : Nat} {H : List (HubPlacement v g)}
variable {M : HubPlacement v g→Fin v→Bool}

namespace ActualHubAllocation
variable (O : ActualHubAllocation H M)

def incomingDegree (y : Fin v) : Nat :=
  (H.attach.map (fun h=>count (List.finRange h.val.pins) (fun j=>decide ((O.assigned h j).tip=y)))).sum

theorem physical_incidence (y : Fin v) :
    count O.physicalEdges (fun e=>backupTouches e y)=hostPinLoad H y+O.incomingDegree y := by
  let inCount (h : {h // h∈H}) := count (List.finRange h.val.pins) (fun j=>decide ((O.assigned h j).tip=y))
  let outCount (h : HubPlacement v g) := if h.site=y then h.pins else 0
  let F (h : {h // h∈H}) := (List.finRange h.val.pins).map (fun j=>(O.assigned h j).edge)
  have inside h : count (F h) (fun e=>backupTouches e y)=outCount h.val+inCount h := by
    unfold count
    rw [←List.countP_eq_length_filter]
    unfold F
    rw [List.countP_map]
    have f (j : Fin h.val.pins) :
        backupTouches (O.assigned h j).edge y=
          (decide (h.val.site=y) || decide ((O.assigned h j).tip=y)) := by
      unfold backupTouches PinName.edge Edge.ofDistinct
      have side := O.host h j
      split <;> simp [Edge.low,Edge.high,side,or_comm]
    simp only [Function.comp_def,f]
    by_cases host : h.val.site=y
    · have n (j : Fin h.val.pins) : ¬(O.assigned h j).tip=y := by
        intro same
        exact (O.assigned h j).distinct ((O.host h j).trans (host.trans same.symm))
      unfold outCount inCount count
      simp [host,n]
    · unfold outCount inCount
      simp only [host,ite_false,decide_false,Bool.false_or,Nat.zero_add,count,List.countP_eq_length_filter]
  unfold physicalEdges count
  change ((H.attach.flatMap F).filter (fun e=>backupTouches e y)).length=_
  rw [List.filter_flatMap,List.length_flatMap]
  change (H.attach.map (fun h=>count (F h) (fun e=>backupTouches e y))).sum=_
  rw [List.map_congr_left (fun h _=>inside h),Graph.sum_map_add]
  congr 1
  unfold hostPinLoad outCount
  exact congrArg List.sum (List.attach_map_val (f:=fun h=>if h.site=y then h.pins else 0) (l:=H))

end ActualHubAllocation

def idealPinDegree (H : List (HubPlacement v g)) (O : Fin v→Fin v→Rat) (y : Fin v) : Rat :=
  (hostPinLoad H y:Rat)+(H.map (fun h=>rosterBase O h y)).sum

private theorem one_sum (h : Fin v) (a : Rat) :
    ((List.finRange v).map (fun z=>if h=z then a else 0)).sum=a := by
  let L := List.finRange v
  have perm : (L.filter (fun z=>decide (h=z))).Perm [h] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun z=>by simp [Eq.comm])
  have t := sum_filter_as_ite L (fun z=>decide (h=z)) (fun _=>a)
  simp only [decide_eq_true_eq] at t
  rw [←t,rat_sum_perm perm,List.map_singleton,List.sum_singleton]

theorem pin_incoming_group (H : List (HubPlacement v g)) (O : Fin v→Fin v→Rat) (y : Fin v) :
    (H.map (fun h=>O h.site y*(h.pins:Rat))).sum=
      anchorSum (fun z=>O z y*(hostPinLoad H z:Rat)) := by
  induction H with
  | nil => simp [anchorSum,hostPinLoad,rat_sum_const,Rat.mul_zero]
  | cons h H ih =>
    rw [List.map_cons,List.sum_cons,ih]
    unfold anchorSum
    have eq (z : Fin v) (_ : z∈List.finRange v) :
        O z y*(hostPinLoad (h::H) z:Rat)=
          (if h.site=z then O h.site y*(h.pins:Rat) else 0)+O z y*(hostPinLoad H z:Rat) := by
      rw [host_load_push,Rat.natCast_add]
      by_cases a : h.site=z
      · have b : O z y=O h.site y := congrArg (fun x=>O x y) a.symm
        simp only [a,ite_true]
        have h := Rat.mul_add (O z y) (hostPinLoad H z:Rat) (h.pins:Rat)
        grind
      · simp only [a,ite_false,Rat.add_zero,Rat.natCast_ofNat,Rat.zero_add]
    rw [List.map_congr_left eq,rat_sum_map_add,one_sum]

/-- The factor (N−1)/N is exact, not an asymptotic substitution
in the two opposed pin-incidence contributions. -/
theorem pin_and_residual_stock (H : List (HubPlacement v g)) {n A : Nat} {δ L : Rat}
    (order : v=2*n+1) (v0 : 0<v) (n0 : 0<n)
    (J : RosterJointBook H n A δ L (rosterLoadProfile H n v0)) (y : Fin v) :
    idealPinDegree H J.pin.O y +
      (((v-1:Nat):Rat)*(v:Rat)⁻¹)*anchorSum (J.residual y)=((v-1:Nat):Rat) := by
  let P := rosterLoadProfile H n v0
  let S := List.finRange v
  let k : Rat := ((v-1:Nat):Rat)
  let Vf : Rat := (v:Rat)
  let O := J.pin.O
  let load (z : Fin v) := (hostPinLoad H z:Rat)
  have kEq : k=2*(n:Rat) := by
    have h : v-1=2*n := by omega
    change ((v-1:Nat):Rat)=_
    rw [h,Rat.natCast_mul,Rat.natCast_ofNat]
  have NN := Rat.inv_mul_cancel (n:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))
  have half := Rat.mul_inv_cancel (2:Rat) (by decide)
  have vv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have form (z : Fin v) (_ : z∈S) : k*(1-J.residual y z)=load y*O y z+O z y*load z := by
    rw [J.exact_residual,kEq]
    change 2*(n:Rat)*(1-(1-((n:Rat)⁻¹*load y*O y z+(n:Rat)⁻¹*load z*O z y)/2))=_
    simp only [Rat.div_def]
    grind
  have R := congrArg List.sum (List.map_congr_left form)
  rw [rat_sum_map_scale,rat_sum_map_sub,rat_sum_const,List.length_finRange,Rat.mul_one,
    rat_sum_map_add,rat_sum_map_scale] at R
  change k*((v:Rat)-(S.map (J.residual y)).sum)=load y*anchorSum (O y)+
    anchorSum (fun z=>O z y*(hostPinLoad H z:Rat)) at R
  rw [show anchorSum (O y)=(v:Rat) from J.pin.normalized y,←pin_incoming_group] at R
  have I : (H.map (fun h=>rosterBase O h y)).sum=
      (v:Rat)⁻¹*(H.map (fun h=>O h.site y*(h.pins:Rat))).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    unfold rosterBase
    grind
  unfold idealPinDegree
  change load y+(H.map (fun h=>rosterBase O h y)).sum+(k*(v:Rat)⁻¹)*(S.map (J.residual y)).sum=k
  rw [I]
  change k*((v:Rat)-(S.map (J.residual y)).sum)=load y*(v:Rat)+(H.map (fun h=>O h.site y*(h.pins:Rat))).sum at R
  have t := congrArg ((v:Rat)⁻¹*·) R
  grind

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Nibble PinMerge
variable {v g K : Nat} {F : Family g} {U D : AtomDecomposition F K}
variable (A : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

theorem pin_source_occurs (h : A.HostHub) (j : Fin h.val.pins) :
    A.pinSource h j∈Leaf.occurrences F := by
  apply Leaf.occurs_iff.mpr
  have q := ((A.valid _).pinsExact _ _).mp (A.pin_of_mem h j)
  unfold pinSource
  obtain ⟨x,m,e⟩ := q.2.2
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · have eq : Edge.ofDistinct (A.originalHub h).val.2 (A.pinOf h j)
        (Graph.adj_ne q.2.2)=x := by
      simp only [a,b,Edge.canonical_low_high]
    exact eq.symm ▸ m
  · have eq : Edge.ofDistinct (A.originalHub h).val.2 (A.pinOf h j)
        (Graph.adj_ne q.2.2)=x := by
      simp only [a,b,Edge.canonical_high_low]
    exact eq.symm ▸ m

theorem original_pin_receipts (I : D.Installed v) (anchors : ∀ i,(D i).anchors=(U i).anchors)
    (same : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x) :
    ∀ e∈O.physicalEdges,∃ p∈I.receipts,p.paid=e := by
  intro e m
  obtain ⟨h,_,p⟩ := List.mem_flatMap.mp m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp p
  let o := A.pinSource h j
  have old := A.pin_source_old h j
  have real : D.Prior o := by
    exact ⟨A.pin_source_occurs h j,by rw [anchors]; exact List.mem_append_left _ old.1,
      by rw [anchors]; exact List.mem_append_left _ old.2⟩
  let p := (⟨o,D.mem_prior.mpr real⟩ : {o // o∈D.prior})
  refine ⟨I.receipt p,List.mem_map.mpr ⟨p,List.mem_attach _ _,rfl⟩,Subtype.ext ?_⟩
  rw [I.receipt_exact,A.pin_source_name O h j]
  change AtomDecomposition.name I.label o=AtomDecomposition.name (A.oldLabel O) o
  unfold AtomDecomposition.name
  rw [same _ _ old.1,same _ _ old.2]

theorem pin_and_ordinary_paid (I : D.Installed v) (anchors : ∀ i,(D i).anchors=(U i).anchors)
    (same : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    (P : PaidOrdinaryAtoms I.templates) (y : Fin v) :
    hostPinLoad A.hub y+O.incomingDegree y+
      count (P.choices.flatMap AtomChoice.edges) (fun e=>backupTouches e y)≤
      (Leaf.spentGraph (I.layout.frame P)).degree y := by
  have b := I.paid_incidence_separated P O.physicalEdges (O.physical_distinct A.hub_key_nd)
    (A.original_pin_receipts O I anchors same) y
  rwa [O.physical_incidence y] at b

end BHPT.AtomPrep.AtomDecomposition.Scaffold
