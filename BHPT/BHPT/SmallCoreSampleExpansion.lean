module
public import BHPT.SmallCoreSampleForecast

@[expose] public section

/-! Actual VL sample expansion. The output is a real reachable
history and weights crossing each arbitrary balanced pair of cuts.
The only inputs are the native site run and its pre-sample ledger. -/
namespace BHPT.SmallCore.SampleFactorial
open SafePairs MaskGram

def guestMass (L : List (Site b p)) (i : Fin b) : Rat :=
  rowMass L (fun s => if s.guest=i then s.weight else 0)

theorem selected_sum (I : List (Fin b)) (id : I.Nodup) (L : List (Site b p)) :
    rowMass L (selectedWeight I)=rowMass I (guestMass L) := by
  unfold guestMass
  rw [rowMass_swap]
  apply rowMass_congr
  intro s _
  exact (rowMass_point I id _ _).symm

def complementary (Y : List (Fin b)) : List (Fin b) :=
  (List.finRange b).filter fun x => decide (x∉Y)

theorem original_split (L : List (Site b p)) (tr : List (Fin b)) (I Y : List (Fin b))
    (length : tr.length=L.length) :
    (originalHits L tr I Y).sum+(originalHits L tr I (complementary Y)).sum=
      rowMass L (selectedWeight I) := by
  induction L generalizing tr with
  | nil => simp [originalHits,rowMass,Rat.zero_add]
  | cons s L ih =>
    cases tr with
    | nil => simp at length
    | cons x tr =>
      have tail := ih tr (by simpa only [List.length_cons,Nat.succ.injEq] using length)
      simp only [originalHits,List.zip_cons_cons,List.map_cons,List.sum_cons] at ⊢
      change
        ((if s.guest∈I ∧ x∈Y then s.weight else 0)+(originalHits L tr I Y).sum)+
        ((if s.guest∈I ∧ x∈complementary Y then s.weight else 0)+(originalHits L tr I (complementary Y)).sum)=
          selectedWeight I s+rowMass L (selectedWeight I)
      have eq : x∈complementary Y ↔ x∉Y := by simp [complementary,List.mem_finRange]
      by_cases hit : x∈Y <;> by_cases chosen : s.guest∈I <;>
        simp only [eq,hit,chosen,true_and,false_and,not_true_eq_false,not_false_eq_true,
          ite_true,ite_false,selectedWeight,Rat.zero_add] <;> grind

theorem original_hit_perm (L : List (Site b p)) (tr : List (Fin b))
    {I J Y Z : List (Fin b)} (guests : I.Perm J) (hosts : Y.Perm Z) :
    originalHits L tr I Y=originalHits L tr J Z := by
  unfold originalHits
  apply List.map_congr_left
  intro e _
  have x := guests.mem_iff (a:=e.1.guest)
  have y := hosts.mem_iff (a:=e.2)
  simp only [x,y]

theorem layout_length (P : PoolLayout b p) (R : ForestRun b n) (L : List (Site b p))
    (fit : actualLayout P R L) : L.length=n := by
  induction R generalizing L with
  | finished =>
    cases L with
    | nil => rfl
    | cons _ _ => exact False.elim fit
  | @draw n A pos nd next ih =>
    cases L with
    | nil => exact False.elim fit
    | cons s L =>
      have h : P.minDenom s.pool≤A.length ∧ (∀ x∈A,P.allows s.guest s.pool x=true) ∧
        ∀ a,actualLayout P (next a) L := fit
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
      rw [List.length_cons,ih ⟨x,hx⟩ L (h.2.2 ⟨x,hx⟩)]

theorem native_sample_expansion (P : PoolLayout b p) (R : ForestRun b n) (L : List (Site b p))
    (fit : actualLayout P R L) (A σ ζ : Rat) (aLarge : 2560≤A) (σ0 : 0<σ)
    (ζ0 : 0≤ζ) (tiny : ζ≤σ/1000000000) (b0 : 0<b)
    (perGuest : ∀ i,A≤guestMass L i ∧ guestMass L i≤(101:Rat)/100*A)
    (smallFloor : ∀ j,(b:Rat)≤23000*(P.minDenom j:Rat))
    (largeFloor : ∀ j,(99:Rat)/100*σ*(P.poolSize j:Rat)≤(P.minDenom j:Rat))
    (cellPay : ∀ i j,siteMass L i j≤(1001:Rat)/1000*A*(P.poolSize j:Rat)/(b:Rat))
    (rectangles : ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→∀ j,
      rowMass I (fun i => hitCountIn P i j Y)≤
        σ*(I.length:Rat)*((P.inPool j Y).length:Rat)+ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)) :
    ∃ tr,R.Reached tr ∧
      ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
        (1:Rat)/5*A*(I.length:Rat)≤(originalHits L tr I (complementary Y)).sum := by
  have A0 : 0≤A := by grind
  have pre (h : Nat) (_h0 : 0<h) (hb : h≤b/2) (I Y : List (Fin b)) (live : (I,Y)∈squareCuts b h) :
      boundedReads R (readsFor P I Y L) ∧ (forecast (readsFor P I Y L)).sum≤sampleCeiling A b h := by
    obtain ⟨J,jm,rest⟩ := List.mem_flatMap.mp live
    obtain ⟨Z,zm,eq⟩ := List.mem_map.mp rest
    cases eq
    have ji := DiffuseOwner.selections_sound jm
    have zy := DiffuseOwner.selections_sound zm
    have jd := (List.nodup_finRange _).sublist ji.2
    have zd := (List.nodup_finRange _).sublist zy.2
    refine ⟨real_layout_read_bound P R L fit _ _,?_⟩
    by_cases short : 1000000*h≤b
    · have W := rowMass_le I (guestMass L) (fun _ => (101:Rat)/100*A)
        (fun i _ => (perGuest i).2)
      rw [rowMass_const,ji.1,←selected_sum _ jd] at W
      unfold sampleCeiling sampleRate
      rw [ite_eq_left short]
      exact small_forecast P I Y L A A0 b0 h zy.1 smallFloor W
    · unfold sampleCeiling sampleRate
      rw [ite_eq_right short]
      exact large_forecast P I Y L A σ ζ A0 σ0 ζ0 tiny b0 h ji.1 zy.1 jd hb short
        largeFloor cellPay (rectangles I Y jd zd)
  obtain ⟨tr,live,pass⟩ := sample_good_trace R b0 A aLarge (fun I Y => readsFor P I Y L) pre
  have len : tr.length=L.length := (DiffuseOwner.reached_length live).trans (layout_length P R L fit).symm
  refine ⟨tr,live,?_⟩
  intro I Y id yd eq cap
  by_cases none : I.length=0
  · have empty : I=[] := List.length_eq_zero_iff.mp none
    subst I
    simp [originalHits,Coins.rat_sum_const,Rat.mul_zero]
  · let J := (List.finRange b).filter (fun i => decide (i∈I))
    let Z := (List.finRange b).filter (fun i => decide (i∈Y))
    have jp : J.Perm I := DiffuseOwner.sorted_subset id
    have zp : Z.Perm Y := DiffuseOwner.sorted_subset yd
    have jl := jp.length_eq
    have zl : Z.length=I.length := zp.length_eq.trans eq.symm
    have jsub : J.Sublist (List.finRange b) := List.filter_sublist
    have zsub : Z.Sublist (List.finRange b) := List.filter_sublist
    have tests := square_cut_members jsub jl zsub zl
    have bound := pass I.length (by omega) cap J Z tests
    rw [readsFor_same_hits,original_hit_perm L tr jp zp] at bound
    have total := rowMass_le I (fun _ => A) (guestMass L) (fun i _ => (perGuest i).1)
    rw [rowMass_const,←selected_sum _ id] at total
    have split := original_split L tr I Y len
    unfold sampleLimit at bound
    grind

end BHPT.SmallCore.SampleFactorial
