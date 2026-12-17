module
public import BHPT.SmallCoreOwnerTriple

@[expose] public section

/-! The three-owner score detects an actual common-owner intersection
of size at least three. All revealed positions are literal row slots. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs

def rowAt (tr : List (Fin a)) (size : tr.length=8*b) (x : Fin b) (j : Fin 8) : Fin a :=
  (row tr x).get ⟨j.val,by rw [row_length size x]; exact j.isLt⟩

theorem rowAt_original (tr : List (Fin a)) (size : tr.length=8*b) (x : Fin b) (j : Fin 8) :
    rowAt tr size x j=tr[8*x.val+j.val]'(by have h:=x.isLt; have k:=j.isLt; omega) := by
  simp only [rowAt,row,List.get_eq_getElem,List.getElem_take,List.getElem_drop]

theorem rowAt_enum (tr : List (Fin a)) (size : tr.length=8*b) (x : Fin b) :
    (List.finRange 8).map (rowAt tr size x)=row tr x := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,row_length size x]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_finRange,rowAt,List.get_eq_getElem,Fin.val_cast]

theorem row_prefix_fixed {tr : List (Fin a)} (x : Fin b) :
    row (tr.take (prefixSize x)) x=row tr x := by
  simp only [row,prefixSize,List.drop_take,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel_left,
    List.take_take,Nat.min_self]

theorem triple_event {tr : List (Fin a)} (size : tr.length=8*b) {x y : Fin b}
    (order : x.val<y.val) (T : List (Fin 8))
    (hits : ∀ t∈T,rowAt tr size y t∈row tr x) :
    hitAll (row (tr.take (prefixSize x)) x) (tripleFlags x y T) (tr.drop (prefixSize x))=1 := by
  rw [row_prefix_fixed]
  apply hit_of_members (by rw [tripleFlags_length,List.length_drop,size])
  intro i hi hj h
  have ii : i<8*b-prefixSize x := by rwa [tripleFlags_length] at hi
  let I : Fin (8*b-prefixSize x) := ⟨i,ii⟩
  have yes : tripleBit x y T I=true := by simpa only [tripleFlags,List.getElem_ofFn] using h
  obtain ⟨t,tm,eq⟩ := index_of_true_bit order I yes
  have q := congrArg (fun k : Fin (8*b-prefixSize x) => k.val) eq
  change lateIndex x y t=i at q
  have index : prefixSize x+i=8*y.val+t.val := by
    unfold lateIndex at q
    have lower := order
    unfold prefixSize at *
    omega
  have original := hits t tm
  rw [rowAt_original] at original
  simpa only [List.getElem_drop,index] using original

def commonCount (tr : List (Fin a)) (x y : Fin b) : Nat :=
  ((row tr y).filter fun o => decide (o∈row tr x)).length

theorem common_symm {tr : List (Fin a)} (trace : LegalTrace [] tr) (x y : Fin b) :
    commonCount tr x y=commonCount tr y x := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((row_nodup trace y).filter _)
    ((row_nodup trace x).filter _)).mpr
  intro a
  simp [and_comm]

def triples (b : Nat) : List (Fin b × Fin b × List (Fin 8)) :=
  (List.finRange b).flatMap fun x =>
    ((List.finRange b).filter fun y => decide (x.val<y.val)).flatMap fun y =>
      (selections (List.finRange 8) 3).map (fun T => (x,y,T))

theorem triples_length_le (b : Nat) : (triples b).length≤56*b*b := by
  have h : (selections (List.finRange 8) 3 : List (List (Fin 8))).length=56 := by
    rw [selections_size,List.length_finRange]
    decide
  unfold triples
  simp only [List.length_flatMap,List.length_map,h,DegreeLedger.sum_map_const]
  have cap (x : Fin b) :
      ((List.finRange b).filter (fun y => decide (x.val<y.val))).length≤b := by
    have r := List.length_filter_le (fun y : Fin b => decide (x.val<y.val)) (List.finRange b)
    rwa [List.length_finRange] at r
  have cost := DegreeLedger.sum_map_le (List.finRange b)
    (fun x => 56*((List.finRange b).filter (fun y => decide (x.val<y.val))).length)
    (fun _ => 56*b) (fun x _ => Nat.mul_le_mul_left _ (cap x))
  simpa only [DegreeLedger.sum_map_const,List.length_finRange] using cost

def tripleScore (tr : List (Fin a)) (b : Nat) : Rat :=
  rowMass (triples b) (fun p => hitAll (row (tr.take (prefixSize p.1)) p.1)
    (tripleFlags p.1 p.2.1 p.2.2) (tr.drop (prefixSize p.1)))

theorem tripleScore_nonneg (tr : List (Fin a)) (b : Nat) : 0≤tripleScore tr b := by
  have h := rowMass_le (triples b) (fun _ => 0) _ (fun e _ =>
    hitAll_nonneg (row (tr.take (prefixSize e.1)) e.1)
      (tripleFlags e.1 e.2.1 e.2.2) (tr.drop (prefixSize e.1)))
  rwa [rowMass_const,Rat.zero_mul] at h

theorem tripleBudget (b : Nat) (bMin : ownerCutoff≤b) :
    ((8:Rat)/(b/200:Nat))^3*((56*b*b:Nat):Rat)≤(1:Rat)/10000 := by
  have bMin' : 40200≤b := by unfold ownerCutoff at bMin; omega
  have floorPos : 0<b/200 := by omega
  have bPos : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr (by omega)
  have q := owner_floor_ratio b 8 bMin'
  have q0 : (0:Rat)≤(8:Rat)/(b/200:Nat) :=
    Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr floorPos)))
  have q' : (8:Rat)/(b/200:Nat)≤(1608:Rat)/(b:Rat) := by
    simpa only [Rat.natCast_ofNat,show (201:Rat)*8=1608 by decide +kernel] using q
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_pow_mono q0 q' 3) Rat.natCast_nonneg)
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos bPos (n:=3))
  have eq := ratio_power_denominator 1608 (b:Rat) (Rat.ne_of_gt bPos) 3
  have lower : (56:Rat)*1608^3≤(1:Rat)/10000*(b:Rat) := by
    have h := Rat.natCast_le_natCast.mpr bMin
    have z := Rat.mul_le_mul_of_nonneg_left h (by decide +kernel : (0:Rat)≤1/10000)
    have a : (56:Rat)*1608^3≤(1:Rat)/10000*(ownerCutoff:Rat) := by decide +kernel
    exact Rat.le_trans a z
  have upper := Rat.mul_le_mul_of_nonneg_right lower
    (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=b)))
  calc
    _ = ((1608/(b:Rat))^3*(b:Rat)^3)*(56*(b:Rat)^2) := by
      simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      grind
    _ = ((56:Rat)*1608^3)*(b:Rat)^2 := by rw [eq]; grind
    _ ≤ ((1:Rat)/10000*(b:Rat))*(b:Rat)^2 := upper
    _ = _ := by simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]; grind

theorem tripleScore_bound (b : Nat) (bMin : ownerCutoff≤b)
    {R : ForestRun a (8*b)} (live : R.enough (b/200)) :
    R.mean (fun tr => tripleScore tr b)≤(1:Rat)/10000 := by
  let Q := ((8:Rat)/(b/200:Nat))^3
  have bMin' : 10000≤b := by unfold ownerCutoff at bMin; omega
  have cap (e : Fin b × Fin b × List (Fin 8)) (mem : e∈triples b) :
      R.mean (fun tr => hitAll (row (tr.take (prefixSize e.1)) e.1)
        (tripleFlags e.1 e.2.1 e.2.2) (tr.drop (prefixSize e.1)))≤Q := by
    obtain ⟨x,_,outer⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,ym,inside⟩ := List.mem_flatMap.mp outer
    obtain ⟨T,tm,rfl⟩ := List.mem_map.mp inside
    have order : x.val<y.val := of_decide_eq_true (List.mem_filter.mp ym).2
    have facts := selections_sound tm
    exact tripleProbability b bMin' live order T ((List.nodup_finRange _).sublist facts.2) facts.1
  unfold tripleScore
  rw [mean_test_sum]
  apply Rat.le_trans (rowMass_le _ _ (fun _ => Q) cap)
  rw [rowMass_const]
  have q0 : 0≤Q := by
    have pos : 0<b/200 := by omega
    exact Rat.pow_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤8)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (triples_length_le b)) q0)
    (tripleBudget b bMin)

theorem score_enforces_common {tr : List (Fin a)} (size : tr.length=8*b)
    (trace : LegalTrace [] tr) (good : tripleScore tr b<1) (u v : Fin b) (ne : u≠v) :
    commonCount tr u v≤2 := by
  suffices sorted : ∀ (x y : Fin b), x.val<y.val→commonCount tr x y≤2 by
    by_cases h : u.val<v.val
    · exact sorted u v h
    · rw [common_symm trace u v]
      have n : u.val≠v.val := fun eq => ne (Fin.ext eq)
      exact sorted v u (by omega)
  intro x y order
  by_cases ok : commonCount tr x y≤2
  · exact ok
  · let V := (List.finRange 8).filter fun t => decide (rowAt tr size y t∈row tr x)
    have exactLen : V.length=commonCount tr x y := by
      unfold commonCount
      rw [←rowAt_enum tr size y,List.filter_map,List.length_map]
      rfl
    let T := V.take 3
    have len : T.length=3 := by
      rw [List.length_take,Nat.min_eq_left (by omega)]
    have sub : T.Sublist (List.finRange 8) :=
      (List.take_sublist 3 V).trans List.filter_sublist
    have tm := selections_cover sub
    rw [len] at tm
    have directly : (x,y,T)∈triples b := List.mem_flatMap.mpr
      ⟨x,List.mem_finRange _,List.mem_flatMap.mpr
        ⟨y,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true order⟩,
          List.mem_map.mpr ⟨T,tm,rfl⟩⟩⟩
    have all : ∀ t∈T,rowAt tr size y t∈row tr x :=
      fun t mt => of_decide_eq_true (List.mem_filter.mp ((List.take_sublist 3 V).subset mt)).2
    have hit := triple_event size order T all
    have seen := test_not_too_large (triples b) (fun e =>
      hitAll (row (tr.take (prefixSize e.1)) e.1) (tripleFlags e.1 e.2.1 e.2.2)
        (tr.drop (prefixSize e.1)))
      (fun e _ => hitAll_nonneg (row (tr.take (prefixSize e.1)) e.1) (tripleFlags e.1 e.2.1 e.2.2)
        (tr.drop (prefixSize e.1))) (x,y,T) directly
    change hitAll (row (tr.take (prefixSize x)) x) (tripleFlags x y T)
      (tr.drop (prefixSize x))≤tripleScore tr b at seen
    rw [hit] at seen
    grind

end BHPT.SmallCore.DiffuseOwner
