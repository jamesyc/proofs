module
public import BHPT.SmallCoreTerminalFinish

@[expose] public section

/-! Read the already proved rounded second-side estimate on the same
literal original incidences used by the native terminal reserve. -/
namespace BHPT.SmallCore.SafePairs.Native
open ComplementaryFlow

variable {l b u : Nat} (H : Graph l) {q : Fin H.edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1} (C : (nativeShares H q lo hi).Choice)

private theorem second_incidence (a : Fin (H.edges.length+H.edges.length)) :
    C.second a=true↔(graphPairs H).incidence.right a=dest H C (incidentEdge H a) := by
  refine Fin.addCases ?_ ?_ a <;> intro e <;>
    simp only [Shares.Choice.second,Shares.Choice.incFirst,Fin.addCases_left,Fin.addCases_right,
      incidentEdge,graphPairs,Pairs.incidence,id_eq,dest,dite_eq_left (List.get_mem H.edges e),index_exact]
  · cases h : C.firstLow e <;> simp_all
    exact (H.edges.get e).low_ne_high
  · cases h : C.firstLow e <;> simp_all
    exact (H.edges.get e).low_ne_high.symm

theorem second_native_permutation (i : Fin l) :
    ((((nativeShares H q lo hi).row i).filter C.second).map (other (graphPairs H))).Perm
      (secondList H C i) := by
  let Row := ((nativeShares H q lo hi).row i).filter C.second
  have nd : (Row.map (other (graphPairs H))).Nodup := by
    apply List.pairwise_map.mpr
    apply (((List.nodup_finRange _).filter _).filter _).imp_of_mem
    intro a b am bm ne eq
    have x := ((mem_bucket ..).mp (List.mem_filter.mp am).1).2
    have y := ((mem_bucket ..).mp (List.mem_filter.mp bm).1).2
    exact ne (native_neighbor_inj H (x.trans y.symm) eq)
  apply (List.perm_ext_iff_of_nodup nd ((directions H C).back i)).mpr
  intro j
  constructor
  · rintro hm
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp hm
    have iEq : (graphPairs H).incidence.right a=i := ((mem_bucket ..).mp (List.mem_filter.mp am).1).2
    have dEq := (second_incidence H C a).mp (List.mem_filter.mp am).2
    have ri := incidence_endpoints H a
    dsimp only at ri
    have or := orientation H C (incidentEdge H a)
    have otherEq : source H C (incidentEdge H a)=other (graphPairs H) a := by
      rcases ri with z|z <;> rcases or with w|w
      · exact False.elim ((incidentEdge H a).low_ne_high (z.1.symm.trans (dEq.trans w.2)))
      · exact w.1.trans z.2.symm
      · exact w.1.trans z.2.symm
      · exact False.elim ((incidentEdge H a).low_ne_high (w.2.symm.trans (dEq.symm.trans z.1)))
    exact (mem_secondList H C).mpr ⟨incidentEdge H a,List.get_mem _ _,otherEq,dEq.symm.trans iEq⟩
  · intro hm
    obtain ⟨a,am,s,d⟩ := (mem_secondList H C).mp hm
    obtain ⟨e,he⟩ := List.mem_iff_get.mp am
    have atLower : ((graphPairs H).incidence.right (Pairs.lowerInc e))=(H.edges.get e).low := by
      simp only [Pairs.lowerInc,Pairs.incidence,Fin.addCases_left,graphPairs]
    have atUpper : ((graphPairs H).incidence.right (Pairs.upperInc e))=(H.edges.get e).high := by
      simp only [Pairs.upperInc,Pairs.incidence,Fin.addCases_right,graphPairs]
    have gLower : incidentEdge H (Pairs.lowerInc e)=a := by
      simpa only [incidentEdge,Pairs.incidence,Pairs.lowerInc,Fin.addCases_left,id_eq] using he
    have gUpper : incidentEdge H (Pairs.upperInc e)=a := by
      simpa only [incidentEdge,Pairs.incidence,Pairs.upperInc,Fin.addCases_right,id_eq] using he
    rw [he] at atLower atUpper
    rcases orientation H C a with w|w
    · refine List.mem_map.mpr ⟨Pairs.upperInc e,List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact (mem_bucket ..).mpr ⟨List.mem_finRange _,atUpper.trans (w.2.symm.trans d)⟩
      · exact (second_incidence H C _).mpr (atUpper.trans (w.2.symm.trans (congrArg (dest H C) gUpper).symm))
      · simp only [other,graphPairs,Pairs.upperInc,Fin.addCases_right]
        change (H.edges.get e).low=j
        rw [he,←w.1,s]
    · refine List.mem_map.mpr ⟨Pairs.lowerInc e,List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact (mem_bucket ..).mpr ⟨List.mem_finRange _,atLower.trans (w.2.symm.trans d)⟩
      · exact (second_incidence H C _).mpr (atLower.trans (w.2.symm.trans (congrArg (dest H C) gLower).symm))
      · simp only [other,graphPairs,Pairs.lowerInc,Fin.addCases_left]
        change (H.edges.get e).high=j
        rw [he,←w.1,s]

private theorem inc_round_is_invoice (a : Fin (H.edges.length+H.edges.length)) :
    C.incRounded b a=invoice H C b (incidentEdge H a) ((graphPairs H).incidence.right a) := by
  refine Fin.addCases ?_ ?_ a <;> intro e
  · simp only [Shares.Choice.incRounded,incidentEdge,graphPairs,Pairs.incidence,Fin.addCases_left,id_eq]
    change C.lowRound b e=invoice H C b (H.edges.get e) (H.edges.get e).low
    rw [invoice_low H C b _ (List.get_mem _ _),index_exact]
  · simp only [Shares.Choice.incRounded,incidentEdge,graphPairs,Pairs.incidence,Fin.addCases_right,id_eq]
    change C.highRound b e=invoice H C b (H.edges.get e) (H.edges.get e).high
    rw [invoice_high H C b _ (List.get_mem _ _),index_exact]

private theorem nat_perm_sum {x y : List Nat} (h : x.Perm y) : x.sum=y.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons,ih]
  | swap a b t => simp only [List.sum_cons]; omega
  | trans a b ha hb => exact ha.trans hb

theorem second_share_ceiling (w : PairShares l)
    (cap : ∀ e x,(w e x:Rat)≤(invoice H C b e x:Rat)+(u:Rat)) (i : Fin l) :
    (mass (secondList H C i) (fun j => secondShare H C w j i):Rat)≤
      (b:Rat)*((14:Rat)/25*rowMass ((nativeShares H q lo hi).row i) (nativeShares H q lo hi).incBase+
      (2002+(168:Rat)/625)+(1:Rat)/1000*(((nativeShares H q lo hi).row i).length:Rat))+
      ((u:Rat)+(1:Rat)/2)*(((nativeShares H q lo hi).row i).length:Rat) := by
  let L := ((nativeShares H q lo hi).row i).filter C.second
  let pay a := w (incidentEdge H a) ((graphPairs H).incidence.right a)
  have eqMass : mass (secondList H C i) (fun j => secondShare H C w j i)=mass L pay := by
    unfold mass
    have eq := nat_perm_sum ((second_native_permutation H C i).map (fun j => secondShare H C w j i))
    rw [List.map_map] at eq
    rw [←eq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a am
    have iEq : (graphPairs H).incidence.right a=i := ((mem_bucket ..).mp (List.mem_filter.mp am).1).2
    have dEq := (second_incidence H C a).mp (List.mem_filter.mp am).2
    have ri := incidence_endpoints H a
    dsimp only at ri
    have or := orientation H C (incidentEdge H a)
    have src : source H C (incidentEdge H a)=other (graphPairs H) a := by
      rcases ri with z|z <;> rcases or with w|w
      · exact False.elim ((incidentEdge H a).low_ne_high (z.1.symm.trans (dEq.trans w.2)))
      · exact w.1.trans z.2.symm
      · exact w.1.trans z.2.symm
      · exact False.elim ((incidentEdge H a).low_ne_high (w.2.symm.trans (dEq.symm.trans z.1)))
    change secondShare H C w (other (graphPairs H) a) i=pay a
    unfold pay
    rw [←src,←iEq,dEq]
    exact pair_value H C (f:=fun e => w e (dest H C e)) (List.get_mem _ _)
  rw [eqMass]
  apply C.corrected_second_ceiling b u pay _ i
  intro a
  rw [inc_round_is_invoice H C]
  exact cap _ _

end BHPT.SmallCore.SafePairs.Native

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BlockEligibility

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (used : List (Orientation.Arc (m+1+p)))
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {u : Nat} (K : CorrectedRows (withoutCycle Z.l) (Z.demandBeforeCycle used) (width n R) u
  (invoice (withoutCycle Z.l) C (width n R))
  (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))

/-- The actual second reserve fits with slack using the original native
weighted incidence estimate, the physical fringe allowance, and the
rounded plus integer correction budget. -/
theorem native_reserve_room (scale : Scale n R δ) (accepted : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    (small_width : 10000000*width n R≤n) (total : Z.l*width n R≤2*n+1)
    (correction : ((u:Rat)+(1:Rat)/2)*(Z.l:Rat)≤(n:Rat)/100)
    (base : ∀ i,
      let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
      (width n R:Rat)*rowMass ((nativeShares (withoutCycle Z.l) q lo hi).row i)
        (nativeShares (withoutCycle Z.l) q lo hi).incBase≤t+(n:Rat)/1000) :
    ∀ i,Z.secondTotal used C K i≤Z.intactSize i := by
  intro i
  let H := withoutCycle Z.l
  let S := nativeShares H q lo hi
  let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
  let b := width n R
  have w (e : Edge Z.l) (x : Fin Z.l) :
      (K.shares e x:Rat)≤(invoice H C b e x:Rat)+(u:Rat) := by
    have z := Rat.intCast_le_intCast.mpr (K.range e x).2
    push_cast at z
    exact z
  have second := second_share_ceiling H C (b:=b) (u:=u) K.shares w i
  change (Z.secondTotal used C K i:Rat)≤_ at second
  have reserve := (Z.unspent scale accepted thin cheap (Z.reg_mem i)).2
  change (16:Rat)/25*t≤(Z.intactSize i:Rat) at reserve
  have tlo := Z.row_mean scale accepted (Z.reg_mem i)
  change (n:Rat)/2≤t at tlo
  have rowLen : (S.row i).length≤Z.l := by
    rw [row_degree H]
    exact native_row_upper H (w:=q) (lo:=lo) (hi:=hi) i
  have xcap := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right b rowLen)
  have totalCap := Rat.natCast_le_natCast.mpr total
  have tiny := Rat.natCast_le_natCast.mpr small_width
  have rowCast := Rat.natCast_le_natCast.mpr rowLen
  have extra := Rat.mul_le_mul_of_nonneg_left rowCast
    (show 0≤(u:Rat)+(1:Rat)/2 from Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel))
  have baseCap := base i
  have npos : 1≤(n:Rat) := Rat.natCast_le_natCast.mpr scale.npos
  change (b:Rat)*rowMass (S.row i) S.incBase≤t+(n:Rat)/1000 at baseCap
  push_cast at xcap totalCap tiny
  rw [Rat.mul_comm ((S.row i).length:Rat)] at xcap
  change ((u:Rat)+(1:Rat)/2)*(((S.row i).length):Rat)≤_ at extra
  change (Z.l:Rat)*(b:Rat)≤2*(n:Rat)+1 at totalCap
  change 10000000*(b:Rat)≤(n:Rat) at tiny
  apply Rat.natCast_le_natCast.mp
  change (Z.secondTotal used C K i:Rat)≤(Z.intactSize i:Rat)
  grind

end BHPT.SmallCore.Regular.Layout
