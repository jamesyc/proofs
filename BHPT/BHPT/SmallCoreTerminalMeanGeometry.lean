module
public import BHPT.SmallCoreTerminalNativeClosure
public import BHPT.SmallCoreRegularConstants

@[expose] public section

/-! Whole original-load calibration for the terminal affine profile.
Near and far branches use their different actual bin families. -/
namespace BHPT.SmallCore.Regular
open SafePairs SafePairs.Native BlockEligibility

variable {F : Family g} {n m R k : Nat} {D : List (Fin g)} {δ β eta : Rat} {p : Nat}

theorem sorted_far_load_span (S : SortedInput F n m) (eta1 : eta≤1)
    (far : ∀ x,(load F m x:Rat)≤(2-eta)*(n:Rat))
    (x y : Fin (m+1)) :
    (load F m x:Rat)-(load F m y:Rat)≤(1-eta/2)*(n:Rat) := by
  have n0 : 0≤(n:Rat) := Rat.natCast_nonneg
  have half := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)/2≤1-eta/2 by grind) n0
  have lowY := Regular.half (S.band y).1
  by_cases x0 : 0<load F m x
  · obtain ⟨i,ix,_,last⟩ := last_guest x0
    have c := allocate_prefix_least (sizes F) i y
    change prefixLoad (sizes F) (slot F m) i (slot F m i)≤prefixLoad (sizes F) (slot F m) i y at c
    change load F m x=prefixLoad (sizes F) (slot F m) i x+sizes F i at last
    rw [ix] at c
    have ey := Nat.le_trans c (prefix_le_bin (sizes F) (slot F m) i y)
    by_cases empty : prefixLoad (sizes F) (slot F m) i x=0
    · rw [empty,Nat.zero_add] at last
      have xx := Rat.natCast_le_natCast.mpr (S.bounded i)
      rw [last]
      grind
    · obtain ⟨j,jlt,jx,_⟩ := prefix_positive_guest (Nat.pos_of_ne_zero empty)
      have cmp := S.sorted j i (Nat.le_of_lt jlt)
      have hj := prefix_guest_le (a:=sizes F) jlt jx
      have doubled : 2*sizes F i≤load F m x := by omega
      have dx := Rat.natCast_le_natCast.mpr doubled
      have y := Rat.natCast_le_natCast.mpr ey
      have e := congrArg (fun t : Nat => (t:Rat)) last
      have farX := far x
      push_cast at dx e
      grind
  · have eq := Nat.eq_zero_of_not_pos x0
    rw [eq]
    have y0 : 0≤(load F m y:Rat) := Rat.natCast_nonneg
    grind

namespace Layout
variable {G : Family (m+1)} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem terminal_mean_pair_span (scale : Scale n R δ) (gap : Rat)
    (span : ∀ x y,((G x).size:Rat)-((G y).size:Rat)≤gap)
    (i j : Fin Z.l) :
    Z.terminalMean i-Z.terminalMean j≤gap := by
  let A := BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len
  let B := BlockClass.originalBlock G (Z.regBlock j) (Z.regRow j).len
  have each (x y) : ((A x).size:Rat)-((B y).size:Rat)≤gap := span _ _
  have every x : ((A x).size:Rat)≤exactMean B+gap := by
    have h := DiffuseOwner.exactMean_ge B scale.wpos (((A x).size:Rat)-gap) (fun y => by
      have q := each x y
      grind)
    grind
  have out := DiffuseOwner.exactMean_le A scale.wpos (exactMean B+gap) every
  change exactMean A-exactMean B≤gap
  grind

theorem terminal_mean_near_band (scale : Scale n R δ) (gap : Rat)
    (lo : ∀ x,(1-gap)*(n:Rat)≤((G x).size:Rat))
    (hi : ∀ x,((G x).size:Rat)≤(n:Rat)) (i : Fin Z.l) :
    (1-gap)*(n:Rat)≤Z.terminalMean i ∧ Z.terminalMean i≤(n:Rat) := by
  exact ⟨DiffuseOwner.exactMean_ge _ scale.wpos _ (fun _ => lo _),
    DiffuseOwner.exactMean_le _ scale.wpos _ (fun _ => hi _)⟩

theorem terminal_primary_count (total : m+1+p=2*n+1) :
    Z.l*width n R+Z.fringeLabels.length=2*n+1 := by
  have h := Z.sizes
  unfold l
  simp only [fringeLabels,activeFringe,List.length_append,List.length_map,List.length_finRange]
  omega

theorem terminal_mean_near_average (scale : Scale n R δ) (gap : Rat)
    (lo : ∀ x,(1-gap)*(n:Rat)≤((G x).size:Rat))
    (hi : ∀ x,((G x).size:Rat)≤(n:Rat)) (l0 : 0<Z.l) :
    (1-gap)*(n:Rat)≤rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat) ∧
    rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)≤(n:Rat) := by
  have positive := Rat.natCast_pos.mpr l0
  constructor
  · apply le_div_from_mul positive
    have a := rowMass_le (List.finRange Z.l) (fun _ => (1-gap)*(n:Rat)) Z.terminalMean
      (fun i _ => (Z.terminal_mean_near_band scale gap lo hi i).1)
    rwa [rowMass_const,List.length_finRange] at a
  · apply div_le_from_mul positive
    have a := rowMass_le (List.finRange Z.l) Z.terminalMean (fun _ => (n:Rat))
      (fun i _ => (Z.terminal_mean_near_band scale gap lo hi i).2)
    rwa [rowMass_const,List.length_finRange] at a

def terminalOmitted : List (Fin (m+1)) :=
  excluded F m D++Z.chosen.donors.flatten++Z.roster.debris

private theorem original_block_sum {b : Nat} (B : List (Fin (m+1))) (len : B.length=b) :
    rowMass B (fun x => ((G x).size:Rat))=
      (totalEdges (BlockClass.originalBlock G B len):Rat) := by
  cases len
  have names := exact_mean_weights (BlockClass.originalBlock G B rfl)
  have h : (List.finRange B.length).map B.get=B := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  unfold rowMass at names ⊢
  calc
    (B.map (fun x => ((G x).size:Rat))).sum =
      (((List.finRange B.length).map B.get).map (fun x => ((G x).size:Rat))).sum :=
      congrArg (fun U : List (Fin (m+1)) => (U.map (fun x => ((G x).size:Rat))).sum) h.symm
    _ = _ := by rw [List.map_map]; exact names

theorem terminal_original_load_mass (scale : Scale n R δ) :
    (width n R:Rat)*rowMass (List.finRange Z.l) Z.terminalMean+
      rowMass Z.terminalOmitted (fun x => ((G x).size:Rat))=(totalEdges G:Rat) := by
  let U := Z.chosen.regular
  let w := fun x : Fin (m+1) => ((G x).size:Rat)
  have flip : (U.flatten++Z.terminalOmitted).Perm (List.finRange (m+1)) := by
    have k := Z.original_labels
    unfold terminalOmitted
    apply List.Perm.trans _ k
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=U.flatten) (l₂:=excluded F m D++Z.chosen.donors.flatten)).append_right
        Z.roster.debris)
  have eq := Nibble.rat_sum_perm flip w
  rw [List.map_append,List.sum_append] at eq
  change rowMass U.flatten w+rowMass Z.terminalOmitted w=rowMass (List.finRange (m+1)) w at eq
  rw [exact_mean_weights G] at eq
  have sumFlat (L : List (List (Fin (m+1)))) :
      rowMass L.flatten w=rowMass L (fun B => rowMass B w) := by
    induction L with
    | nil => rfl
    | cons B L ih =>
      simp only [List.flatten_cons,rowMass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
  rw [sumFlat] at eq
  have enum : (List.finRange U.length).map U.get=U := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  have blockMass (i : Fin Z.l) :
      rowMass (U.get i) w=(width n R:Rat)*Z.terminalMean i := by
    let B := Z.regBlock i
    let W := BlockClass.originalBlock G B (Z.regRow i).len
    have E := exact_mean_total W scale.wpos
    exact (original_block_sum B (Z.regRow i).len).trans E.symm
  rw [←enum] at eq
  have W : rowMass ((List.finRange U.length).map U.get) (fun B => rowMass B w)=
      (width n R:Rat)*rowMass (List.finRange Z.l) Z.terminalMean := by
    rw [←rowMass_scale]
    unfold rowMass
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun i _ => blockMass i))
  exact W ▸ eq

theorem terminal_removed_count :
    Z.l*width n R+Z.terminalOmitted.length=m+1 := by
  unfold terminalOmitted l
  simp only [List.length_append]
  have h := Z.sizes
  omega

theorem terminal_physical_mean (scale : Scale n R δ) (l0 : 0<Z.l)
    (low : (m+1)*n≤totalEdges G) (high : totalEdges G≤(m+1)*n+n)
    (cap : ∀ x,(G x).size≤2*n) :
    let s := (Z.terminalOmitted.length:Rat)
    let den := (width n R:Rat)*(Z.l:Rat)
    let t := rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)
    (n:Rat)-s*(n:Rat)/den≤t ∧ t≤(n:Rat)+(s+1)*(n:Rat)/den := by
  dsimp only
  let s := (Z.terminalOmitted.length:Rat)
  let den := (width n R:Rat)*(Z.l:Rat)
  let mean := rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)
  let lost := rowMass Z.terminalOmitted (fun x => ((G x).size:Rat))
  have lp := Rat.natCast_pos.mpr l0
  have dp : 0<den := Rat.mul_pos (Rat.natCast_pos.mpr scale.wpos) lp
  have sum := Z.terminal_original_load_mass scale
  have comp := congrArg (fun x : Nat => (x:Rat)) Z.terminal_removed_count
  push_cast at comp
  have wd : den+s=(m:Rat)+1 := by unfold den s; grind
  have wdn := congrArg (fun a : Rat => a*(n:Rat)) wd
  have low' := Rat.natCast_le_natCast.mpr low
  have high' := Rat.natCast_le_natCast.mpr high
  push_cast at low' high'
  have loss := rowMass_le Z.terminalOmitted (fun x => ((G x).size:Rat))
    (fun _ => 2*(n:Rat)) (fun x _ => by simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (cap x))
  rw [rowMass_const] at loss
  change lost≤2*(n:Rat)*s at loss
  have loss0 : 0≤lost := by
    have h := rowMass_le Z.terminalOmitted (fun _ => 0) (fun x => ((G x).size:Rat))
      (fun _ _ => Rat.natCast_nonneg)
    rw [rowMass_const,Rat.zero_mul] at h
    exact h
  have eq : mean*den=(width n R:Rat)*rowMass (List.finRange Z.l) Z.terminalMean := by
    unfold mean den
    rw [Rat.mul_comm (width n R:Rat) (Z.l:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt lp),Rat.mul_comm]
  have sumEq : mean*den+lost=(totalEdges G:Rat) := by rw [eq]; exact sum
  have l := Rat.div_mul_cancel (a:=s*(n:Rat)) (Rat.ne_of_gt dp)
  have u := Rat.div_mul_cancel (a:=(s+1)*(n:Rat)) (Rat.ne_of_gt dp)
  change (n:Rat)-s*(n:Rat)/den≤mean ∧ mean≤(n:Rat)+(s+1)*(n:Rat)/den
  constructor
  · apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,l]
    grind
  · apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.add_mul,u]
    grind

end Layout
end BHPT.SmallCore.Regular
