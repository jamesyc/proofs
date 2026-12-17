module
public import BHPT.SmallCoreSpreadPanel

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

local notation "Ix" => (Fin (List.length (spreadLabels Z A)))
local notation "G₁" => (fun i : Ix => Z.exceptionalFamily (List.get Q i))

namespace SpreadPanel
open SampleFactorial
variable (P : Z.SpreadPanel A S)

theorem zip_same (L : List α) (f : α→β') (g : α→γ') :
    (L.map f).zip (L.map g)=L.map (fun u => (f u,g u)) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih,List.map_cons]

theorem scale_nat (L : List α) (f : α→Nat) (a : Rat) :
    (L.map (fun u => a*(f u:Rat))).sum=a*(mass L f:Rat) := by
  induction L with
  | nil => simp [mass,Rat.mul_zero]
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    change _=a*((f x+mass L f:Nat):Rat)
    rw [Rat.natCast_add,Rat.mul_add]

include S in
theorem rank_member (i : Ix) : ranks Q (memberID Z A i)=i := by
  exact Fin.ext (S.labelND.idxOf_getElem _ _)

noncomputable def shot (i : Ix) := (headIDs Z A S i).map (P.addr Z A S i)
noncomputable def credits (I Y : List Ix) (i : Ix) := mass (headIDs Z A S i)
  (fun u => if i∈I ∧ P.addr Z A S i u∉Y then tipCount ((G₁) i) u else 0)

theorem row_hit (I Y : List Ix) (i : Ix) :
    (originalHits (siteRow Z A S (memberID Z A i)) (P.shot Z A S i) I (complementary Y)).sum=
      normalizeBill p*(P.credits Z A S I Y i:Rat) := by
  let L := headIDs Z A S i
  have place : P.shot Z A S i=L.attach.map (fun u => P.addr Z A S i u.val) :=
    List.attach_map_val.symm
  let cost := fun u => if i∈I ∧ P.addr Z A S i u∉Y then tipCount ((G₁) i) u else 0
  have sc := scale_nat L cost (normalizeBill p)
  apply Eq.trans _ sc
  unfold originalHits
  rw [place,siteRow,zip_same,List.map_map]
  rw [←List.attach_map_val (l:=L) (f:=fun u => normalizeBill p*(cost u:Rat))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  change (if ranks Q (memberID Z A i)∈I ∧ P.addr Z A S i u.val∈complementary Y
    then normalizeBill p*(tipCount ((G₁) i) u.val:Rat) else 0)=_
  rw [rank_member Z A S]
  simp only [complementary,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,cost]
  split <;> simp [Rat.mul_zero]

theorem all_hit (I Y : List Ix) (idx : List Ix) :
    (originalHits (idx.flatMap fun i => siteRow Z A S (memberID Z A i))
      (idx.flatMap (P.shot Z A S)) I (complementary Y)).sum=
      normalizeBill p*(mass idx (P.credits Z A S I Y):Rat) := by
  induction idx with
  | nil => simp [mass,originalHits,Rat.mul_zero]
  | cons i idx ih =>
    have n : (siteRow Z A S (memberID Z A i)).length=(P.shot Z A S i).length := by
      rw [siteRow,List.length_map,List.length_attach,shot,List.length_map]
    rw [List.flatMap_cons,List.flatMap_cons,originalHits,List.zip_append n,List.map_append,List.sum_append]
    change (originalHits _ _ _ _).sum+(originalHits _ _ _ _).sum=
      normalizeBill p*((P.credits Z A S I Y i+mass idx (P.credits Z A S I Y):Nat):Rat)
    rw [P.row_hit Z A S,ih,Rat.natCast_add,Rat.mul_add]

theorem exactTrace {tr : List Ix} (seen : (P.ordered Z A S).flatMap (SpreadRow.trace Z A S)=tr.map (Q).get) :
    tr=(List.finRange d₀).flatMap (P.shot Z A S) := by
  have base : (P.ordered Z A S).flatMap (SpreadRow.trace Z A S)=
      ((List.finRange d₀).flatMap (P.shot Z A S)).map (Q).get := by
    rw [ordered,List.flatMap_map,List.map_flatMap]
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    change (headIDs Z A S i).map (P.f i).image=(P.shot Z A S i).map (Q).get
    rw [shot,List.map_map]
    exact List.map_congr_left (fun u h => P.position Z A S i u (List.mem_append_left _ h))
  have h := seen.symm.trans base
  apply List.ext_getElem
  · simpa using congrArg List.length h
  intro i hi hj
  have a := congrArg (fun v => v[i]?) h
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at a
  exact Fin.ext (S.labelND.eq_of_getElem_eq _ _ (Option.some.inj a))

theorem sample_exact {tr : List Ix} (seen : (P.ordered Z A S).flatMap (SpreadRow.trace Z A S)=tr.map (Q).get)
    (I Y : List Ix) :
    (originalHits (sampleTable Z A S (Q).attach) tr I (complementary Y)).sum=
      normalizeBill p*(mass (List.finRange d₀) (P.credits Z A S I Y):Rat) := by
  have ids : (Q).attach=(List.finRange d₀).map (memberID Z A) := by
    apply List.ext_getElem
    · simp
    intro j h k
    rw [List.getElem_attach,List.getElem_map,List.getElem_finRange]
    rfl
  rw [P.exactTrace Z A S seen,sampleTable,ids,List.flatMap_map]
  exact P.all_hit Z A S I Y _

theorem earned (I Y : List Ix) :
    mass (List.finRange d₀) (P.credits Z A S I Y)≤((P.copies Z A S).crossing I Y).length := by
  rw [copies,copy_cross _ _ (included Z A S)]
  apply DegreeLedger.sum_map_le
  intro i _
  unfold credits siteIDs bothSites
  rw [mass_append_exact]
  exact Nat.le_add_right _ _

theorem panel_expansion {tr : List Ix}
    (seen : (P.ordered Z A S).flatMap (SpreadRow.trace Z A S)=tr.map (Q).get)
    (good : ∀ I Y : List Ix,I.Nodup→Y.Nodup→I.length=Y.length→I.length≤d₀/2→
        19/100*10000*(I.length:Rat)≤
          (originalHits (sampleTable Z A S (Q).attach) tr I (complementary Y)).sum) :
    (P.copies Z A S).BalancedExpansion (19/100*(p:Rat)) := by
  intro I Y ni ny eq le
  have h := good I Y ni ny eq le
  rw [P.sample_exact Z A S seen I Y] at h
  have pos : 0<normalizeBill p := Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr S.positive))
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [←Rat.mul_assoc,←Rat.mul_assoc (normalizeBill p),Rat.mul_comm (normalizeBill p) (19/100),Rat.mul_assoc (19/100),normalize_one S.positive]
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (P.earned Z A S I Y))
    (Rat.le_of_lt pos))

theorem integral_factor {tr : List Ix}
    (seen : (P.ordered Z A S).flatMap (SpreadRow.trace Z A S)=tr.map (Q).get)
    (bound : ∀ j : Ix,100*(p:Rat)-(p:Rat)/1000≤
      (forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat) ∧
      (forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000)
    (good : ∀ I Y : List Ix,I.Nodup→Y.Nodup→I.length=Y.length→I.length≤d₀/2→
        19/100*10000*(I.length:Rat)≤
          (originalHits (sampleTable Z A S (Q).attach) tr I (complementary Y)).sum)
    (active : p≤20*d₀) :
    Nonempty (PaidLayers (P.copies Z A S) p) := by
  obtain ⟨receipt⟩ := spread_reserve_relaxed (P.copies Z A S) (by have := S.large;omega) p
    (P.panel_band Z A S bound) (P.panel_expansion Z A S seen good)
  exact pay_layers receipt
end SpreadPanel

variable (tips : List (Fin (m+1+p)×Nat))
  (size : mass tips Prod.snd+4*n*(spreadLabels Z A).length≤tipStop n*(Z.restLabels.length/100))
  (cap : ∀ y,forestLoad tips y≤tipStop n+k/2)

include r in
theorem native_spread_factor (tiny : 10^30*b₀≤n) :
    ∃ P : Z.SpreadPanel A S,∃ tr : List Ix,
    ∃ Y : SpreadEnd Z A S (spread_begin Z A tips size cap) (Q).attach (tr.map (Q).get),
      Y.rows=P.ordered Z A S ∧ Nonempty (PaidLayers (P.copies Z A S) p) := by
  obtain ⟨tr,Y,cols,good⟩ := full_spread_band Z A S r tips size cap tiny
  obtain ⟨P,eq⟩ := SpreadPanel.roster_eq Z A S Y.idsEq
  have seen := Y.trEq
  rw [eq] at seen cols
  exact ⟨P,tr,Y,eq,P.integral_factor Z A S seen cols good r.rates.active⟩
end BHPT.SmallCore.Regular.Layout
