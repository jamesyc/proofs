module
public import BHPT.PathCaseMultiplicityGeometry
public import BHPT.PathCaseMultiplicityChoose
public import BHPT.PathCLaunchScatter

@[expose] public section

/-! Stage B and Stage C use the very same original path IDs and
exterior images as the multiplicity experiment. The test counts
repeated requests, not distinct pairs after deleting duplicates. -/
namespace BHPT.PathCase.StageG
open AtomPrep AtomPrep.Parity Coins Nibble CPanel
variable {b m : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)}
    {C : Plans B} (X : Exterior C b)
local notation "V" => Fin (hostOrder b)

def actualPairHit (x y : V) (a : Ticket C) : Bool :=
  pairTest x y (endsAt X a)

theorem tip_retained (a : Tip C) : ¬(C a.1.1).cutInterior (tipVertex C a) := by
  obtain ⟨⟨i,a⟩,u⟩ := a
  cases u
  · exact ((C i).keeps_endpoints a).1
  · exact ((C i).keeps_endpoints a).2

theorem tip_image_unique (a d : Tip C) (same : a.1.1=d.1.1)
    (eq : X.image (site C a).1 (site C a).2=X.image (site C d).1 (site C d).2) :
    a=d := by
  apply site_injective C
  obtain ⟨⟨i,a⟩,u⟩ := a
  obtain ⟨⟨j,d⟩,t⟩ := d
  change i=j at same
  subst j
  apply congrArg (fun z : Fin (F i).order => (⟨i,z⟩ : AtomDecomposition.Site F))
  exact X.injective i _ _ (tip_retained (C:=C) (⟨i,a⟩,u))
    (tip_retained (C:=C) (⟨i,d⟩,t)) eq

theorem actual_pair_orientation (x y : V) (ne : x≠y) (a : Ticket C)
    (h : actualPairHit X x y a=true) :
    (startAt X a=x ∧ stopAt X a=y) ∨ (startAt X a=y ∧ stopAt X a=x) := by
  simp only [actualPairHit,pairTest,endsAt,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq] at h
  rcases h with ⟨h|h,k|k⟩
  · exact False.elim (ne (h.trans k.symm))
  · exact .inl ⟨h.symm,k.symm⟩
  · exact .inr ⟨k.symm,h.symm⟩
  · exact False.elim (ne (h.trans k.symm))

theorem actual_pair_distinct_guest (x y : V) (ne : x≠y) (a d : Ticket C)
    (diff : a≠d) (ha : actualPairHit X x y a=true) (hd : actualPairHit X x y d=true) :
    a.1≠d.1 := by
  intro same
  rcases actual_pair_orientation X x y ne a ha with h|h <;>
    rcases actual_pair_orientation X x y ne d hd with k|k
  · exact diff (congrArg Prod.fst (tip_image_unique X (a,false) (d,false) same (h.1.trans k.1.symm)))
  · exact diff (congrArg Prod.fst (tip_image_unique X (a,false) (d,true) same (h.1.trans k.2.symm)))
  · exact diff (congrArg Prod.fst (tip_image_unique X (a,true) (d,false) same (h.2.trans k.1.symm)))
  · exact diff (congrArg Prod.fst (tip_image_unique X (a,true) (d,true) same (h.2.trans k.2.symm)))


include X in
theorem crop_count_le (rows : m≤hostOrder b) :
    (tickets C).length≤(hostOrder b)^2 := by
  let c := fun (a : Ticket C)=>(a.1,startAt X a)
  let W := (tickets C).map c
  let Q := (List.finRange m).flatMap (fun i=>(List.finRange (hostOrder b)).map (Prod.mk i))
  have nd : W.Nodup := by
    apply List.pairwise_map.mpr
    apply (ticket_nodup C).imp
    intro a d ne e
    have same := congrArg Prod.fst e
    have lo := congrArg Prod.snd e
    exact ne (congrArg Prod.fst (tip_image_unique X (a,false) (d,false) same lo))
  have sub : W⊆Q := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_map.mpr
      ⟨startAt X a,List.mem_finRange _,rfl⟩⟩
  have h := nd.length_le_of_subset sub
  change ((tickets C).map c).length≤Q.length at h
  rw [List.length_map] at h
  apply Nat.le_trans h
  rw [show Q.length=(hostOrder b)*m from by
    simp only [Q,List.length_flatMap,List.length_map,List.length_finRange,DegreeLedger.sum_map_const]]
  simpa [Nat.pow_succ] using Nat.mul_le_mul_left (hostOrder b) rows

theorem crop_hit_to_seven (r : Nat) (cap : ∀ x y,x≠y→(tickets C).countP (actualPairHit X x y)≤r) :
    ∀ x y,x≠y→(allSevenPairs X).countP (pairTest x y)≤r := by
  intro x y ne
  have sub : ((realAddresses C).filter fun a=>lengthAt a==7).Sublist (tickets C) :=
    List.filter_sublist
  have h := sub.countP_le (p:=actualPairHit X x y)
  unfold allSevenPairs
  rw [List.countP_map]
  exact Nat.le_trans h (cap x y ne)

def distinctHostPairs (b : Nat) : List (Fin (hostOrder b)×Fin (hostOrder b)) :=
  ((List.finRange (hostOrder b)).flatMap (fun x=>(List.finRange (hostOrder b)).map (Prod.mk x))).filter
    (fun xy=>decide (xy.1≠xy.2))

theorem distinct_host_pairs_cap (b : Nat) :
    (distinctHostPairs b).length≤(hostOrder b)^2 := by
  unfold distinctHostPairs
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [List.length_flatMap,List.length_map,List.length_finRange,DegreeLedger.sum_map_const,
    Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_refl _

theorem distinct_host_pairs_mem (x y : V) (ne : x≠y) : (x,y)∈distinctHostPairs b :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,List.mem_finRange _,
    List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩,decide_eq_true ne⟩

/-- The required exact Stage B exterior survives precisely when the
combined matching-plus-reserve trajectory survives. The endpoint
budget is passed to Stage C with original request IDs unchanged. -/
theorem choose_stage_B_scattered {S : Type} (T : List (BoundedStep S)) (s : S)
    (A : List S→Exterior C b) (mI : m≤hostOrder b) (M : Rat) (M0 : 0≤M)
    (N0 : 0<hostOrder b) (big : 16*M^12≤(hostOrder b:Rat))
    (good : (1/16:Rat)<survivingMass T s)
    (joint : ∀ u∈distinctHostPairs b,∀ X,X.Nodup→X⊆tickets C→X.length=12→
      manyHistory (T.map BoundedStep.trial) s (fun z=>X.all (actualPairHit (A z) u.1 u.2))≤
        (M/(hostOrder b:Rat)^2)^12) :
    ∃ z∈histories (T.map BoundedStep.trial) s,passes (T.map BoundedStep.guard) z.1=true ∧
      ∀ x y,x≠y→(allSevenPairs (A z.1)).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  classical
  obtain ⟨z,hz,ok,hit⟩ := choose_good_nonoverloaded T s (tickets C) (ticket_nodup C)
    (distinctHostPairs b) (hostOrder b) N0 (crop_count_le (A []) mI) (distinct_host_pairs_cap b)
    M M0 big (fun u h=>actualPairHit (A h) u.1 u.2) good joint
  refine ⟨z,hz,ok,crop_hit_to_seven (A z.1) _ ?_⟩
  intro x y ne
  have t := hit (x,y) (distinct_host_pairs_mem x y ne)
  change (tickets C).countP (actualPairHit (A z.1) x y) < fourthUp (hostOrder b)+12 at t
  omega

end BHPT.PathCase.StageG
