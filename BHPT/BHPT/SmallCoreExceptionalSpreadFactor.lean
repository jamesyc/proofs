module
public import BHPT.SmallCoreExpansion
public import BHPT.SmallCoreExceptionalCyclicGroup

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open BipartiteCopies

variable {m c p : Nat} {G : BipartiteCopies m m c}

private theorem one_in_bucket {L : List (Fin c)} {key : Fin c→Fin m} {i : Fin m}
    (size : (bucket L key i).length=1) :
    ∃ e, e∈L ∧ key e=i ∧ ∀ f∈L,key f=i→f=e := by
  have pos : 0<(bucket L key i).length := by omega
  obtain ⟨e,em⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  have a := (mem_bucket _ _ _ _).mp em
  refine ⟨e,a.1,a.2,?_⟩
  intro f fm eq
  have h := (mem_bucket _ _ _ _).mpr ⟨fm,eq⟩
  obtain ⟨u,ue⟩ := List.get_of_mem em
  obtain ⟨v,ve⟩ := List.get_of_mem h
  have same : u=v := Fin.ext (by have a := u.isLt; have b := v.isLt; omega)
  exact ve.symm.trans (same.symm ▸ ue)

structure PaidLayers (G : BipartiteCopies m m c) (p : Nat) where
  copy : Fin p→Fin m→Fin c
  guest : ∀ h i,G.left (copy h i)=i
  exactTail : ∀ h y,∃ i,G.right (copy h i)=y
  tailInj : ∀ h {i k},G.right (copy h i)=G.right (copy h k)→i=k
  uniqueLayer : ∀ {h k i j},copy h i=copy k j→h=k ∧ i=j

/-- The scalar spread-reserve calibration from Mixed §3.2, including
odd spread-set cardinalities. The sample expansion and degree band
refer to literal copies. Neither the placement claims nor the sample
probability are assumed proven by this conversion. -/
theorem spread_reserve (G : BipartiteCopies m m c) (m2 : 2≤m) (p : Nat)
    (band : G.DegreeBand (100*(p:Rat)) ((p:Rat)/1000))
    (sample : G.BalancedExpansion ((p:Rat)/5)) :
    Nonempty (G.Reserve p) := by
  have eb : (1/100000:Rat)*(100*(p:Rat))=(p:Rat)/1000 := by
    rw [←Rat.mul_assoc,show (1/100000:Rat)*100=1/1000 by decide +kernel]
    simp [Rat.mul_comm,Rat.div_def]
  have es : (1/500:Rat)*(100*(p:Rat))=(p:Rat)/5 := by
    rw [←Rat.mul_assoc,show (1/500:Rat)*100=1/5 by decide +kernel]
    simp [Rat.mul_comm,Rat.div_def]
  have pos := Rat.natCast_nonneg (a:=p)
  have t0 : 0≤100*(p:Rat) := Rat.mul_nonneg (by decide +kernel) pos
  have point : (p:Rat)≤(1/100:Rat)*(100*(p:Rat)) := by
    rw [←Rat.mul_assoc,show (1/100:Rat)*100=1 by decide +kernel,Rat.one_mul]
    exact Rat.le_refl
  exact G.paper_reserve m2 (100*(p:Rat)) (1/100000) (1/500) (1/100) (1/1000) p
    t0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) point
    (by decide +kernel) (by decide +kernel) (eb.symm ▸ band) (es.symm ▸ sample)

open Classical in
/-- Native reserve gives one exact original copy per guest per passive
head, and an exact tail permutation. A copy cannot be spent at a
second head. -/
theorem pay_layers (R : G.Reserve p) : Nonempty (PaidLayers G p) := by
  let factor := R.factor.copies
  let W := G.restrict factor
  let rs := R.layers.matching
  let getRow (h : Fin p) : List (Fin factor.length) := rs.get (Fin.cast R.layers.number.symm h)
  have rowMem (h : Fin p) : getRow h∈rs := List.get_mem _ _
  have one (h : Fin p) (i : Fin m) := one_in_bucket (R.layers.leftOnce (getRow h) (rowMem h) i)
  let pick (h : Fin p) (i : Fin m) : Fin factor.length := Classical.choose (one h i)
  have pickSpec (h : Fin p) (i : Fin m) := Classical.choose_spec (one h i)
  have flat := layer_copies_distinct R.layers
  have disjoint := (List.pairwise_flatten.mp flat).2
  have differ {h k : Fin p} (ne : h≠k) : ∀ a∈getRow h,a∉getRow k := by
    intro x xh xk
    have hm : h.val<rs.length := by rw [R.layers.number]; exact h.isLt
    have km : k.val<rs.length := by rw [R.layers.number]; exact k.isLt
    have hh : h.val≠k.val := fun eq => ne (Fin.ext eq)
    have pp : rs[h.val]=getRow h := rfl
    have qq : rs[k.val]=getRow k := rfl
    rcases Nat.lt_or_gt_of_ne hh with hlt|klt
    · exact disjoint.rel_getElem_of_lt hm km hlt x (pp.symm ▸ xh) x (qq.symm ▸ xk) rfl
    · exact disjoint.rel_getElem_of_lt km hm klt x (qq.symm ▸ xk) x (pp.symm ▸ xh) rfl
  let pickReal (h : Fin p) (i : Fin m) : Fin c := factor.get (pick h i)
  refine ⟨⟨pickReal,fun h i => (pickSpec h i).2.1,?_,?_,?_⟩⟩
  · intro h y
    obtain ⟨e,em,tail,_⟩ := one_in_bucket (R.layers.rightOnce (getRow h) (rowMem h) y)
    let i := W.left e
    have same := (pickSpec h i).2.2 e em rfl
    change e=pick h i at same
    exact ⟨i,by change W.right (pick h i)=y; rw [←same]; exact tail⟩
  · intro h i k same
    let tail := W.right (pick h i)
    obtain ⟨e,_,_,uniq⟩ :=
      one_in_bucket (R.layers.rightOnce (getRow h) (rowMem h) tail)
    have h1 : pick h i=e := uniq _ (pickSpec h i).1 rfl
    have h2 : pick h k=e := uniq _ (pickSpec h k).1 same.symm
    have g1 : W.left (pick h i)=i := (pickSpec h i).2.1
    have g2 : W.left (pick h k)=k := (pickSpec h k).2.1
    exact g1.symm.trans ((congrArg W.left (h1.trans h2.symm)).trans g2)
  · intro h k i j same
    have copyID : pick h i=pick k j :=
      Fin.ext (R.factor.unique.eq_of_getElem_eq _ _ same)
    have futureMem : pick k j∈getRow k := (pickSpec k j).1
    have now : pick h i∈getRow h := (pickSpec h i).1
    have layerSame : h=k := Classical.byContradiction (fun ne => differ ne _ now
      (copyID.symm ▸ futureMem))
    have g1 : W.left (pick h i)=i := (pickSpec h i).2.1
    have g2 : W.left (pick k j)=j := (pickSpec k j).2.1
    have guestSame : i=j := g1.symm.trans (copyID.symm ▸ g2)
    exact ⟨layerSame,guestSame⟩

end BHPT.SmallCore.ExceptionalSpread
