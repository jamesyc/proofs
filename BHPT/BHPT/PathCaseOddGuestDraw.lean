module
public import BHPT.PathCaseDPairLaws
public import BHPT.PathCaseOddExpansion

@[expose] public section

/-! Choose all passage guests for the odd host from one actual
eligible list. Oversample once, observe every reverse-neighbor row,
and then trim to the genuine integral quota. The chosen set is
retained by exact membership, not only matching density. -/
namespace BHPT.PathCase.OddRow
open BHPT.Coins BHPT.Nibble BHPT.SmallCore BHPT.TerminalMoments

variable {v g : Nat}

theorem sampled_guests (Z : List (Fin g)) (nd : Z.Nodup) (N K q extra : Nat)
    (p ε : Rat) (ε0 : 0<ε) (pOK : 0≤p ∧ p≤1)
    (card : Z.length≤N) (many : v+1≤N^K) (large : rawCutoff K ε 2≤N)
    (allow : Fin g→Fin v→Bool)
    (massLower : (q:Rat)*(N:Rat)⁻¹+ε≤p*(Z.length:Rat)*(N:Rat)⁻¹)
    (massUpper : p*(Z.length:Rat)*(N:Rat)⁻¹+ε≤((q+extra:Nat):Rat)*(N:Rat)⁻¹)
    (lo : Nat) (reverse : ∀ x,(lo+extra:Nat)*(N:Rat)⁻¹+ε≤
      p*((Z.countP fun i => allow i x):Rat)*(N:Rat)⁻¹) :
    ∃ S : List (Fin g),S.Nodup ∧ S⊆Z ∧ S.length=q ∧
      ∀ x,lo≤S.countP (fun i => allow i x) := by
  let L := (List.finRange v).map some ++ [none]
  let good (x : Option (Fin v)) (i : Fin g) := match x with
    | none => true
    | some z => allow i z
  let R (x : Option (Fin v)) := Z.filter (good x)
  have n0 : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have pos : 0<(N:Rat)⁻¹ := Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)
  let scale := (N:Rat)⁻¹
  let term (i : Fin g) : TestTerm (Fin g) := ⟨[(i,true)],scale,Rat.le_of_lt pos⟩
  let T (x : Option (Fin v)) := (R x).map term
  have rd (x) : (R x).Nodup := nd.filter _
  have rL (x) : (R x).length≤N := Nat.le_trans (List.length_filter_le ..) card
  have tests : L.length≤N^K := by simpa only [L,List.length_append,List.length_map,List.length_finRange,List.length_singleton] using many
  have W : ∀ x,∀ a∈T x,a.weight≤1/(N:Rat) ∧ a.bits.length≤1 := by
    intro x a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨by simp [Rat.div_def,scale,term],by change 1≤1; exact Nat.le_refl _⟩
  have degree (x : Option (Fin v)) (i : Fin g) : ((T x).filter (·.inspects i)).length≤1 := by
    unfold T
    rw [List.filter_map,List.length_map]
    apply singleton_count_by_unique _ (rd x)
    intro a b _ _ am bm
    have a' : i=a := by simpa [term,Function.comp_def,TestTerm.inspects_iff] using am
    have b' : i=b := by simpa [term,Function.comp_def,TestTerm.inspects_iff] using bm
    exact a'.symm.trans b'
  have size x : (T x).length≤1*N := by simpa [T] using rL x
  have hi : rawCutoff K ε (1+(1:Rat)*1)≤N := by
    change rawCutoff K ε (1+(1:Rat)*1)≤N
    have e : (1+(1:Rat)*1)=2 := by grind
    rwa [e]
  obtain ⟨ω,mem,obs⟩ := chooseRawUnits K 1 1 ε ε0 N hi Z (fun _ => p) L T nd
    (fun _ _ => pOK) tests (fun x _ => size x) (fun x _ => W x) (fun x _ i _ => degree x i)
  let U := Z.filter ω
  have mx (x : Option (Fin v)) :
      score (T x) ω=((U.countP (good x):Nat):Rat)*scale := by
    have e (i : Fin g) : takes (term i).bits ω=ω i := by
      cases h : ω i <;> simp [term,takes,validBit,h]
    have f : ((R x).filter ω).length=U.countP (good x) := by
      unfold R U
      rw [List.countP_eq_length_filter,List.filter_filter,List.filter_filter]
      congr 1
      apply List.filter_congr
      intro a _
      exact Bool.and_comm _ _
    unfold T score
    rw [List.map_map]
    have h (i : Fin g) : (term i).score ω=scale*indicator (ω i) := by
      rw [TestTerm.score,e]
    change (((R x).map fun i => (term i).score ω)).sum=_
    rw [List.map_congr_left (fun i _ => h i),rat_sum_map_scale]
    unfold indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,f,Rat.mul_comm]
  have pred (x : Option (Fin v)) :
      expectation (fun _ => p) Z (score (T x)) = p*((R x).length:Rat)*scale := by
    have E : score (T x)=fun ω => ((R x).map fun i => (term i).score ω).sum := by
      funext ω
      simp only [score,T,List.map_map,Function.comp_def]
    rw [E]
    rw [expectation_sum]
    have one (i : Fin g) (h : i∈R x) :
        expectation (fun _ => p) Z ((term i).score) = scale*p := by
      change expectation _ _ (fun ω => scale*indicator (takes [(i,true)] ω))=_
      rw [exp_scale,joint_event _ _ _ nd (by simp) (by
        intro a m
        have e : a=i := List.mem_singleton.mp m
        exact e.symm ▸ (List.mem_filter.mp h).1)]
      simp [prescribedWeight,Rat.mul_one]
    rw [List.map_congr_left one,rat_sum_const]
    grind
  have hnone : (none : Option (Fin v))∈L := by simp [L]
  have m := obs none hnone
  rw [mx none,pred none] at m
  have g0 : U.countP (good none) = U.length := by simp [good,List.countP_eq_length_filter]
  have z0 : (R none).length=Z.length := by simp [R,good]
  rw [g0,z0] at m
  have low : q≤U.length := by
    apply Rat.natCast_le_natCast.mp
    apply Rat.le_of_mul_le_mul_right _ pos
    change (q:Rat)*scale≤_
    grind
  have high : U.length≤q+extra := by
    apply Rat.natCast_le_natCast.mp
    apply Rat.le_of_mul_le_mul_right _ pos
    change _ ≤ ((q+extra:Nat):Rat)*scale
    grind
  let S := U.take q
  have e1 : S.length=q := by simp [S,Nat.min_eq_left low]
  have Ssub : S⊆U := List.take_subset _ _
  have SN : S.Nodup := (nd.filter ω).take
  have tail : (U.drop q).length≤extra := by simp only [List.length_drop]; omega
  refine ⟨S,SN,fun i h => (List.mem_filter.mp (Ssub h)).1,e1,?_⟩
  intro x
  have stem : some x∈L := List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
  have xf := obs (some x) stem
  rw [mx (some x),pred (some x)] at xf
  have qr : (R (some x)).length=Z.countP (fun i => allow i x) := List.countP_eq_length_filter.symm
  rw [qr] at xf
  have m : lo+extra≤U.countP (fun i => allow i x) := by
    apply Rat.natCast_le_natCast.mp
    apply Rat.le_of_mul_le_mul_right _ pos
    change (((lo+extra:Nat):Rat)*scale)≤((U.countP (fun i => allow i x):Nat):Rat)*scale
    have r := reverse x
    have x1 := xf.1
    change -ε<((U.countP (fun i => allow i x):Nat):Rat)*scale -
      p*((Z.countP (fun i => allow i x):Nat):Rat)*scale at x1
    grind
  have count_eq := congrArg (List.countP (fun i => allow i x)) (List.take_append_drop q U)
  rw [List.countP_append] at count_eq
  have s := List.countP_le_length (l:=U.drop q) (p:=fun i => allow i x)
  change lo≤(U.take q).countP _
  omega

end BHPT.PathCase.OddRow
