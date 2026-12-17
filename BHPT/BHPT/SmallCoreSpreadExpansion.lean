module
public import BHPT.SmallCoreSpreadMarch
public import BHPT.SmallCoreExceptionalSpreadSample

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSpread SampleFactorial SafePairs
namespace SpreadMarch
variable {w n : Nat}
theorem reached_any (R : ForestRun w n) : ∃ tr,R.Reached tr := by
  induction R with
  | finished => exact ⟨[],.finish⟩
  | draw A pos nd next ih =>
    obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    obtain ⟨tr,hit⟩ := ih ⟨x,h⟩
    exact ⟨x::tr,.step hit⟩

theorem transport (R : ForestRun w n) (Q : List (Fin w)) (floor : Nat)
    (size : R.enough floor) (inside : ∀ tr,R.Reached tr → tr⊆Q) :
    ∃ B : ForestRun Q.length n,B.enough floor ∧ ∀ tr,B.Reached tr → R.Reached (tr.map Q.get) := by
  induction R with
  | finished =>
    refine ⟨.finished,trivial,?_⟩
    intro tr h
    cases h
    exact .finish
  | @draw n A pos nd next ih =>
    have sub : A⊆Q := by
      intro a ha
      obtain ⟨tr,h⟩ := reached_any (next ⟨a,ha⟩)
      exact inside _ (.step h) List.mem_cons_self
    let pick (v : {a // a∈A}) : Fin Q.length := ⟨Q.idxOf v.val,List.idxOf_lt_length_iff.mpr (sub v.property)⟩
    let L := A.attach.map pick
    have same : L.map Q.get=A := by
      unfold L
      rw [List.map_map,List.map_congr_left (g:=fun i => i.val) (by
        intro i _;exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (sub i.property)))]
      simp
    have lnd : L.Nodup := by
      have a : (L.map Q.get).Nodup := by rw [same];exact nd
      exact (List.pairwise_map.mp a).imp fun h eq => h (congrArg Q.get eq)
    have len : L.length=A.length := by simp [L]
    let back (i : {a // a∈L}) : {a // a∈A} :=
      ⟨Q.get i.val,by rw [←same];exact List.mem_map_of_mem i.property⟩
    have all := fun (a : {i // i∈A}) => ih a (size.2 a) (fun tr h _ hm =>
      inside _ (.step h) (List.mem_cons_of_mem _ hm))
    let follow := fun i => Classical.choose (all (back i))
    have lenpos : 0<L.length := by omega
    refine ⟨.draw L lenpos lnd follow,?_,?_⟩
    · rw [ForestRun.enough]
      exact ⟨Nat.le_trans size.1 (Nat.le_of_eq len.symm),fun i => (Classical.choose_spec (all (back i))).1⟩
    intro tr h
    cases h with
    | @step _ _ _ _ _ i tr pr =>
      exact .step ((Classical.choose_spec (all (back i))).2 tr pr)

def ranks (Q : List (Fin w)) (x : {a // a∈Q}) : Fin Q.length :=
  ⟨Q.idxOf x.val,List.idxOf_lt_length_iff.mpr x.property⟩

theorem rank_list (Q : List (Fin w)) (nd : Q.Nodup) :
    Q.attach.map (ranks Q)=List.finRange Q.length := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange]
  apply Fin.ext
  simp only [ranks,List.getElem_attach]
  exact nd.idxOf_getElem _ _

end SpreadMarch
open SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)

theorem history_sub {k t : Nat} {B : Z.SpreadState A k t} {ids : List (Z.SpreadID A)} {tr}
    (H : SpreadHistory Z A S B ids tr) : tr⊆spreadLabels Z A := by
  induction H with
  | nil => simp
  | step receipt _ ih =>
    intro x hm
    rcases List.mem_append.mp hm with h|h
    · rw [←receipt.hits] at h
      obtain ⟨u,um,rfl⟩ := List.mem_map.mp h
      exact (receipt.center u um).1
    exact ih h

def normalizeBill (p : Nat) := (10000:Rat)*(p:Rat)⁻¹

theorem normalize_nonneg (pos : 0<p) : 0≤normalizeBill p :=
  Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)))

theorem normalize_one (pos : 0<p) : normalizeBill p*(p:Rat)=10000 := by
  unfold normalizeBill
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pos)),Rat.mul_one]

noncomputable def sampleSite (i : Z.SpreadID A)
    (u : {a // a∈centers Z A S i.property}) : SampleFactorial.Site (spreadLabels Z A).length 1 where
  guest := ranks _ i
  pool := 0
  weight := normalizeBill p*(tipCount (Z.exceptionalFamily i.val) u.val:Rat)
  weight0 := Rat.mul_nonneg (normalize_nonneg S.positive) Rat.natCast_nonneg
  weight1 := by
    have hit := (S.source i.val i.property).eachAux u.val
      (of_decide_eq_true (List.mem_filter.mp u.property).2)
    have small : 10000*tipCount (Z.exceptionalFamily i.val) u.val≤p := by
      unfold AuxiliaryJ at hit
      omega
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr S.positive)
    rw [Rat.mul_assoc,Rat.mul_comm _ (p:Rat),←Rat.mul_assoc,normalize_one S.positive,Rat.one_mul]
    exact_mod_cast small

noncomputable def siteRow (i : Z.SpreadID A) :=
  (centers Z A S i.property).attach.map (sampleSite Z A S i)

noncomputable def sampleTable (ids : List (Z.SpreadID A)) := ids.flatMap (siteRow Z A S)

theorem sample_length (ids : List (Z.SpreadID A)) :
    (sampleTable Z A S ids).length=sampleTotal Z A S ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [sampleTable,List.flatMap_cons,List.length_append,sampleTotal,Nat.add_comm]
    rw [sampleTable] at ih
    rw [ih,siteRow,List.length_map,List.length_attach,occ,spread_sample_sites]

noncomputable def rowValue (i : Z.SpreadID A) :=
  normalizeBill p*(mass (centers Z A S i.property) (tipCount (Z.exceptionalFamily i.val)):Rat)

private theorem massCast (l : List α) (f : α→Nat) : rowMass l (fun u => (f u:Rat))=(mass l f:Rat) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [rowMass,mass,List.map_cons,List.sum_cons,Rat.natCast_add] at *
    rw [ih]

theorem row_value (i : Z.SpreadID A) :
    rowMass (siteRow Z A S i) SampleFactorial.Site.weight = rowValue Z A S i := by
  unfold rowMass siteRow
  rw [List.map_map]
  change ((centers Z A S i.property).attach.map (fun u =>
    normalizeBill p*(tipCount (Z.exceptionalFamily i.val) u.val:Rat))).sum=_
  rw [List.attach_map_val (f:=fun u => normalizeBill p*(tipCount (Z.exceptionalFamily i.val) u:Rat))]
  exact (rowMass_scale _ (fun u => (tipCount (Z.exceptionalFamily i.val) u:Rat)) _).trans
    (congrArg (normalizeBill p * ·) (massCast _ _))

private theorem row_each (i : Z.SpreadID A) (j : Fin (spreadLabels Z A).length) :
    guestMass (siteRow Z A S i) j =
      if ranks _ i=j then rowValue Z A S i else 0 := by
  unfold guestMass
  by_cases same : ranks _ i=j
  · rw [ite_eq_left same,←row_value]
    apply rowMass_congr
    intro s sm
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp sm
    exact ite_eq_left same
  rw [ite_eq_right same]
  have zero := rowMass_const (siteRow Z A S i) 0
  rw [Rat.zero_mul] at zero
  apply Eq.trans _ zero
  apply rowMass_congr
  intro s sm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp sm
  exact ite_eq_right same

theorem rank_mass (ids : List (Z.SpreadID A)) (j : Fin (spreadLabels Z A).length) :
    guestMass (sampleTable Z A S ids) j =
      rowMass ids (fun i => if ranks _ i=j then rowValue Z A S i else 0) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have one := row_each Z A S i j
    simp only [guestMass,sampleTable,List.flatMap_cons,rowMass,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih one ⊢
    rw [one,ih]

theorem row_bounds (i : Z.SpreadID A) :
    10000≤rowValue Z A S i ∧ rowValue Z A S i≤1001/1000*10000 := by
  have perm : (centers Z A S i.property).Perm (S.source i.val i.property).sample :=
    (S.timeline i.val i.property).sampleExact
  let f := tipCount (Z.exceptionalFamily i.val)
  have h : mass (centers Z A S i.property) f=mass (S.source i.val i.property).sample f :=
    (perm.map _).sum_nat
  obtain ⟨a,b⟩ := (S.source i.val i.property).sampleWeight
  unfold rowValue
  rw [show mass (centers Z A S i.property) (tipCount (Z.exceptionalFamily i.val))=_ from h]
  have first := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr a) (normalize_nonneg S.positive)
  rw [normalize_one S.positive] at first
  refine ⟨first,?_⟩
  have bound := Rat.natCast_le_natCast.mpr b
  rw [Rat.natCast_mul,Rat.natCast_mul] at bound
  have second := Rat.mul_le_mul_of_nonneg_left bound (normalize_nonneg S.positive)
  rw [←Rat.mul_assoc,Rat.mul_comm (normalizeBill p),Rat.mul_assoc,←Rat.mul_assoc (normalizeBill p),
    Rat.mul_comm (normalizeBill p) ((1001:Nat):Rat),Rat.mul_assoc _ (normalizeBill p),normalize_one S.positive] at second
  change 1000*(normalizeBill p*(mass (S.source i.val i.property).sample f:Rat))≤1001*10000 at second
  grind

theorem table_bound (j : Fin (spreadLabels Z A).length) :
    10000≤guestMass (sampleTable Z A S (spreadLabels Z A).attach) j ∧
      guestMass (sampleTable Z A S (spreadLabels Z A).attach) j≤1001/1000*10000 := by
  let Q := spreadLabels Z A
  have one (c : Rat) : rowMass Q.attach (fun i => if ranks Q i=j then c else 0)=c := by
    have h := rowMass_point (List.finRange Q.length) (List.nodup_finRange _) j c
    rw [ite_eq_left (List.mem_finRange _),←rank_list Q S.labelND] at h
    unfold rowMass at *
    rw [List.map_map] at h
    simpa only [Function.comp_def,eq_comm] using h
  rw [rank_mass]
  constructor
  · rw [←one 10000]
    apply rowMass_le
    intro i _
    split
    · exact (row_bounds Z A S i).1
    · exact Rat.le_refl
  · rw [←one (1001/1000*10000)]
    apply rowMass_le
    intro i _
    split
    · exact (row_bounds Z A S i).2
    · exact Rat.le_refl
include S in
theorem native_spread_hyp {k : Nat} (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (pSmall : (p:Rat)≤BlockClass.theta R*(n:Rat))
    (real : A.DonorStock Z) (initial : A.DonorBound Z)
    (active : p≤20*(spreadLabels Z A).length)
    (Wroom : 10^108*(Z.roster.debris.length+width n R)≤Z.restLabels.length)
    (dn : 100*10^100≤n) (lo : n≤k) (hi : k≤4*n) : Z.SpreadHyp A k := by
  have un := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  obtain ⟨_,spill,_,tiny,_⟩ := Z.small_concrete_rates A.peel.remain un sc thin pSmall
  have qlen := S.labelND.length_le_of_subset (List.Subset.trans (label_sub Z A.M .spread) A.peel.remain)
  rw [exceptionActive,List.length_map] at qlen
  have bw : coreBudget n R≤width n R := by
    let q := BlockClass.blockQ R
    have q0 := BlockClass.blockQ_pos sc.Rpos
    have den : 2*q≤SampleSchedule.Plan.coreDen q R := by
      unfold SampleSchedule.Plan.coreDen
      have pow := Nat.pow_pos (n:=100) sc.Rpos
      have le : 2≤22000*R^100 := by omega
      exact Nat.mul_le_mul_right _ le
    have bprod : coreBudget n R*SampleSchedule.Plan.coreDen q R≤n := Nat.div_mul_le_self _ _
    have a := Nat.le_trans (Nat.mul_le_mul_left (coreBudget n R) den) bprod
    have cand := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<2) q0)).mpr a
    change coreBudget n R≤2*(n/(2*BlockClass.blockQ R))
    omega
  refine ⟨sc,ok,?_,?_,⟨S.large,active,?_,by omega,dn,hi,?_,S.labelND,
    (List.nodup_append.mp Z.exception_separate).2.1⟩,real,initial⟩
  · intro x h
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp (A.peel.remain (label_sub Z A.M .spread h))
    have kept := Z.roster.cover.mem_iff.mp (List.mem_append_right _ im)
    have orig : Z.exceptionalFamily (activeHost p i)=G i := by simp [exceptionalFamily,activeHost]
    rw [orig]
    have := ok.upper i kept
    omega
  · intro x h u _
    have c := A.peel.closed x (label_sub Z A.M .spread h) u
    unfold panelOrder at tiny
    rw [List.length_append] at tiny
    unfold tipCount
    omega
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add qlen bw)) Wroom
  · exact fun y yw yq => (List.nodup_append.mp Z.exception_separate).2.2 y
      (List.mem_append_left _ (A.peel.remain (label_sub Z A.M .spread yq))) y yw rfl


theorem native_spread_expand {k : Nat} (r : Z.SpreadHyp A k)
    (tips : List (Fin (m+1+p)×Nat))
    (size : mass tips Prod.snd+4*n*(spreadLabels Z A).length≤tipStop n*(Z.restLabels.length/100))
    (cap : ∀ y,forestLoad tips y≤tipStop n+k/2) :
    let Q := spreadLabels Z A
    ∃ tr : List (Fin Q.length),
      Nonempty (SpreadHistory Z A S (spread_begin Z A tips size cap) Q.attach (tr.map Q.get)) ∧
      ∀ I Y : List (Fin Q.length),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤Q.length/2→
        (19:Rat)/100*10000*(I.length:Rat)≤
          (originalHits (sampleTable Z A S Q.attach) tr I (complementary Y)).sum := by
  let Q := spreadLabels Z A
  obtain ⟨R,en,history⟩ := spread_all Z A S r tips size cap
  obtain ⟨U,room,project⟩ := SpreadMarch.transport R Q _ en (fun tr h =>
    history_sub Z A S (Classical.choice (history tr h)))
  have qpos : 0<Q.length := by
    have act : p≤20*Q.length := r.rates.active
    have hp := S.positive
    omega
  have fp : 0<spreadFloor Q.length := by unfold spreadFloor;omega
  obtain ⟨tr,hit,good⟩ := spread_sample_expansion U _ (sample_length Z A S Q.attach)
    _ fp room qpos (spread_floor_scale _) 10000 (by decide) (table_bound Z A S)
  exact ⟨tr,history _ (project tr hit),good⟩

end BHPT.SmallCore.Regular.Layout
