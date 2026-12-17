module
public import BHPT.SmallCoreBlockClassCode

@[expose] public section

/-! Exact partition of labeled guests into uniform full class blocks,
plus one short tail per enumerated class. This theorem does not
assume any packing or settlement of the residual class tails. -/
namespace BHPT.SmallCore.BlockClass
open SafePairs DiffuseOwner Heavy

private theorem rank_code_read (F : Family m) (R n r : Nat)
    (count : ∀ i,(heavyList (F i) (theta R) n).length=r) (i : Fin m) (j : Fin r) :
    (rankBins (F i) R n)[j.val]?=some (Raw.rankClass F (theta R) n r count i j) := by
  unfold rankBins Raw.rankClass Raw.weight rawRoster
  rw [List.getElem?_map]
  have hi : j.val<(heavyList (F i) (theta R) n).length := by
    rw [count i]; exact j.isLt
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- The key determines the original size bin and the exact data
needed by the corresponding native diffuse or concentrated proof. -/
theorem same_code_profiles (F : Family m) (R n : Nat) (k : Code)
    (same : ∀ i,code F R n i=k) :
    (∀ i,sizeClass F (precision R) n i=k.sizeBin) ∧
    ((∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤precision R*(n:Rat)) ∨
      ∃ r : Nat,∃ count : ∀ i,(heavyList (F i) (theta R) n).length=r,
        (∀ i,∃ u∈(F i).coreLabels,precision R*(n:Rat)<(tipCount (F i) u:Rat)) ∧
        ∀ i a j,Raw.rankClass F (theta R) n r count i j=Raw.rankClass F (theta R) n r count a j) := by
  constructor
  · intro i
    exact congrArg Code.sizeBin (same i)
  have fl (i : Fin m) := congrArg Code.flavor (same i)
  cases hc : k.flavor with
  | diffuse =>
    left
    intro i
    have f : concentratedFlag (F i) R n=false := by simpa [code,hc] using fl i
    exact (diffuse_flag _ _ _).mp f
  | concentrated bins =>
    right
    have z (i : Fin m) : concentratedFlag (F i) R n=true ∧ rankBins (F i) R n=bins := by
      have e := fl i
      by_cases p : concentratedFlag (F i) R n=true
      · exact ⟨p,by simpa [code,hc,p] using e⟩
      · have no : concentratedFlag (F i) R n=false := Bool.eq_false_iff.mpr p
        simp [code,hc,no] at e
    let r := bins.length
    have count (i : Fin m) : (heavyList (F i) (theta R) n).length=r := by
      simpa [rankBins,r] using congrArg List.length (z i).2
    refine ⟨r,count,fun i => (concentrated_flag _ _ _).mp (z i).1,?_⟩
    intro i a j
    have p := rank_code_read F R n r count i j
    have q := rank_code_read F R n r count a j
    rw [(z i).2] at p
    rw [(z a).2] at q
    exact Option.some.inj (p.symm.trans q)

private theorem cut_full {α : Type} (b : Nat) (b0 : 0<b) (L : List α) :
    ∃ C : List (List α),∃ R : List α,
      (∀ B∈C,B.length=b) ∧ R.length<b ∧ C.flatten++R=L := by
  by_cases short : L.length<b
  · exact ⟨[],L,by simp,short,rfl⟩
  obtain ⟨C,R,big,small,rest⟩ := cut_full b b0 (L.drop b)
  refine ⟨L.take b::C,R,?_,small,?_⟩
  · intro B bm
    rcases List.mem_cons.mp bm with eq | old
    · simp [eq,List.length_take,Nat.min_eq_left (show b≤L.length by omega)]
    · exact big B old
  · simpa only [List.flatten_cons,List.append_assoc,rest] using List.take_append_drop b L
termination_by L.length
decreasing_by simp only [List.length_drop]; omega

/-- Generic splitter: keep each actual input ID, record precise
homogeneity, and leave at most b-1 elements for each supplied key. -/
theorem split_classified_labels {α κ : Type} [DecidableEq κ]
    (key : α→κ) (b : Nat) (b0 : 0<b) (keys : List κ) (L : List α)
    (covers : ∀ x∈L,key x∈keys) :
    ∃ C : List (List α),∃ R : List α,
      (∀ B∈C,B.length=b ∧ ∃ k,∀ i∈B,key i=k) ∧
      R.length≤keys.length*(b-1) ∧ (C.flatten++R).Perm L := by
  induction keys generalizing L with
  | nil =>
    have empty : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using covers x hx)
    subst L
    exact ⟨[],[],by simp,by simp,List.Perm.refl _⟩
  | cons k K ih =>
    let Y := L.filter (fun i => decide (key i=k))
    let X := L.filter (fun i => !decide (key i=k))
    obtain ⟨C,R,full,small,hY⟩ := cut_full b b0 Y
    obtain ⟨E,S,g,h,both⟩ := ih X (fun i im =>
      have q := List.mem_filter.mp im
      (List.mem_cons.mp (covers i q.1)).resolve_left (by simpa using q.2))
    refine ⟨C++E,R++S,?_,?_,?_⟩
    · intro B bm
      rcases List.mem_append.mp bm with cm | em
      · refine ⟨full B cm,k,fun i im => ?_⟩
        have ym : i∈Y := hY ▸ List.mem_append_left R (List.mem_flatten_of_mem cm im)
        exact of_decide_eq_true (List.mem_filter.mp ym).2
      · exact g B em
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · have split : ((C.flatten++R)++(E.flatten++S)).Perm L := by
        rw [hY]
        exact (both.append_left Y).trans (List.filter_append_perm _ _)
      rw [List.flatten_append]
      simp only [List.append_assoc] at split ⊢
      have move := ((List.perm_append_comm (l₁:=E.flatten) (l₂:=R)).append_right S).append_left C.flatten
      simp only [List.append_assoc] at move
      exact move.trans split

def blockQ (R : Nat) : Nat := (classBound R+1)*R^2

theorem blockQ_pos {R : Nat} (R0 : 0<R) : 0<blockQ R :=
  Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pow_pos R0)

theorem block_room (R n : Nat) (R0 : 0<R) :
    ((classBound R+1:Nat):Rat)*(evenBlock (blockQ R) n:Rat)≤theta R*(n:Rat) := by
  have raw := Rat.natCast_le_natCast.mpr (evenBlock_mul_le (blockQ R) n)
  rw [blockQ,Rat.natCast_mul,Rat.natCast_mul] at raw
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=2) R0))
  rw [theta_inverse,show ((R^2:Nat):Rat)⁻¹*(n:Rat)*((R^2:Nat):Rat)=(n:Rat) by
    rw [Rat.mul_comm _ ((R^2:Nat):Rat),←Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos (n:=2) R0))),Rat.one_mul]]
  rw [Rat.mul_assoc,Rat.mul_comm (evenBlock (blockQ R) n:Rat),←Rat.mul_assoc]
  exact raw

theorem block_fits_ranks (R n r : Nat) (R0 : 0<R) (rankCap : r≤maxRank R)
    (large : heavyBlockCutoff (blockQ R) (maxRank R)≤n) :
    2^r≤evenBlock (blockQ R) n := by
  have exp := Nat.pow_le_pow_right (by decide : 0<2) rankCap
  exact Nat.le_trans exp (heavyBlock_present _ _ _ (blockQ_pos R0) large)

def originalBlock (F : Family m) (L : List (Fin m)) {b : Nat} (len : L.length=b) : Family b :=
  fun i => F (L.get (Fin.cast len.symm i))

theorem allocate_original_classes (F : Family m) (L : List (Fin m)) (labels : L.Nodup)
    (R n : Nat) (R0 : 0<R) (n0 : 0<n) (large : 2*blockQ R≤n)
    (guest : ∀ i∈L,2≤(F i).size ∧ (F i).size≤2*n) :
    let b := evenBlock (blockQ R) n
    ∃ C : List (List (Fin m)),∃ debris : List (Fin m),
      (C.flatten++debris).Nodup ∧ (C.flatten++debris).Perm L ∧
      debris.length≤classBound R*(b-1) ∧ debris.length<classBound R*b ∧
      ∀ B∈C,∃ len : B.length=b,∃ k,∀ i,code (originalBlock F B len) R n i=k := by
  let b := evenBlock (blockQ R) n
  have b0 : 0<b := evenBlock_pos _ _ (blockQ_pos R0) large
  obtain ⟨C,D,h,cap,perm⟩ := split_classified_labels (code F R n) b b0 (keys R) L
    (fun i im => code_mem_keys F R n R0 n0 i (guest i im).1 (guest i im).2)
  rw [keys_length] at cap
  have B0 : 0<classBound R := by
    unfold classBound sizeAlphabet
    exact Nat.mul_pos (by omega) (by omega)
  have strict : D.length<classBound R*b := by
    have a := Nat.mul_lt_mul_of_pos_left (show b-1<b by omega) B0
    omega
  refine ⟨C,D,perm.nodup_iff.mpr labels,perm,cap,strict,?_⟩
  intro B bm
  obtain ⟨len,k,same⟩ := h B bm
  exact ⟨len,k,fun i => same _ (List.get_mem _ _)⟩

end BHPT.SmallCore.BlockClass
