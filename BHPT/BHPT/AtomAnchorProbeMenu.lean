module
public import BHPT.AtomAnchorProbeObservation

@[expose] public section

/-! Every heterogeneous test used at an adaptive prefix is drawn
from a polynomial-size fixed catalogue, keyed by literal names
and a color. A future target is never inserted retroactively. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

abbrev ProbeLedger (v g c : Nat) :=
  Fin g→List (Fin v)→Fin v→Fin c→Fin v→Rat

noncomputable def NativeAnchorPaint.probeMenu (P : NativeAnchorPaint v g c) (z : Fin v)
    (Q : Name v g→Name v g→Prop) (r : Nat) (b : ProbeLedger v g c) (M : Rat) (M0 : 0≤M)
    (room : ∀ i L target color x,Box (P.queryCoeff
      (fun y => P.clippedProbe (fixedQueryWindow Q r i (L++[target])) (b i L target color) i L target y*
        P.probeScale color target y) i L x) M) :
    List (AtomTupleForecast v g c) :=
  (List.finRange g).flatMap (fun i => (shortHistories v 2).flatMap (fun L => (List.finRange v).flatMap (fun target =>
    (List.finRange c).map (fun color =>
      P.probeForecast z target color (fixedQueryWindow Q r i (L++[target]))
        (P.clippedProbe (fixedQueryWindow Q r i (L++[target])) (b i L target color) i L target) i L M M0
        (room i L target color)))))

theorem NativeAnchorPaint.probe_mem (P : NativeAnchorPaint v g c) (z : Fin v)
    (Q : Name v g→Name v g→Prop) (r : Nat) (b : ProbeLedger v g c) (M : Rat) (M0 : 0≤M)
    (room : ∀ i L target color x,Box (P.queryCoeff
      (fun y => P.clippedProbe (fixedQueryWindow Q r i (L++[target])) (b i L target color) i L target y*
        P.probeScale color target y) i L x) M)
    (i : Fin g) (L : List (Fin v)) (target : Fin v) (color : Fin c) (short : L.length≤2) :
    P.probeForecast z target color (fixedQueryWindow Q r i (L++[target]))
      (P.clippedProbe (fixedQueryWindow Q r i (L++[target])) (b i L target color) i L target) i L M M0
      (room i L target color)∈P.probeMenu z Q r b M M0 room :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr ⟨L,short_history_mem L short,
    List.mem_flatMap.mpr ⟨target,List.mem_finRange _,List.mem_map.mpr ⟨color,List.mem_finRange _,rfl⟩⟩⟩⟩

theorem NativeAnchorPaint.probe_menu_shape (P : NativeAnchorPaint v g c) (z : Fin v)
    (Q : Name v g→Name v g→Prop) (r : Nat) (b : ProbeLedger v g c) (M : Rat) (M0 : 0≤M)
    (room : ∀ i L target color x,Box (P.queryCoeff
      (fun y => P.clippedProbe (fixedQueryWindow Q r i (L++[target])) (b i L target color) i L target y*
        P.probeScale color target y) i L x) M)
    {J : AtomTupleForecast v g c} (member : J∈P.probeMenu z Q r b M M0 room) :
    J.free=1 ∧ J.tags.length≤4 ∧ ∀ T∈labelTuples v J.free,J.legal T=true→
      (J.tagsAt T).Pairwise (fun u w =>
        ¬PairWithin Q r (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) := by
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp member
  obtain ⟨L,l,q⟩ := List.mem_flatMap.mp p
  obtain ⟨target,_,a⟩ := List.mem_flatMap.mp q
  obtain ⟨color,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨d,rd,mt⟩ := List.mem_flatMap.mp l
  have rl := List.mem_range.mp rd
  have e := label_tuple_length mt
  refine ⟨rfl,?_,fun T m yes => P.public_probe_separated Q r z target i L color _ M M0 _ T m yes⟩
  simp only [NativeAnchorPaint.probeForecast,NativeAnchorPaint.queryTags,List.length_append,
    List.length_cons,List.length_map,List.length_nil]
  omega

theorem two_history_count (v : Nat) :
    (shortHistories v 2).length=1+v+v^2 := by
  rw [shortHistories,List.length_flatMap,show List.range (2+1)=[0,1,2] by decide]
  simp only [label_tuple_count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.pow_zero,Nat.pow_one,Nat.add_zero]
  omega

theorem NativeAnchorPaint.probe_menu_count (P : NativeAnchorPaint v g c) (z : Fin v)
    (Q : Name v g→Name v g→Prop) (r : Nat) (b : ProbeLedger v g c) (M : Rat) (M0 : 0≤M)
    (room : ∀ i L target color x,Box (P.queryCoeff
      (fun y => P.clippedProbe (fixedQueryWindow Q r i (L++[target])) (b i L target color) i L target y*
        P.probeScale color target y) i L x) M)
    (big : 2≤v) (guests : g≤2*v) (colors : c≤v) : (P.probeMenu z Q r b M M0 room).length≤v^8 := by
  rw [NativeAnchorPaint.probeMenu]
  simp only [List.length_flatMap,List.length_map,DegreeLedger.sum_map_const,List.length_finRange,two_history_count]
  have v1 : 1≤v^2 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have v2 : v≤v^2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<v) (show 1≤2 by decide)
  have h : 1+v+v^2≤3*v^2 := by omega
  have b0 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul colors (Nat.le_refl v)) h) guests
  have b1 : (v*v)*(3*v^2)*(2*v)=6*v^5 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    calc
      _ = (3*2)*(v*v*v*v*v) := by ac_rfl
      _ = _ := rfl
  rw [b1] at b0
  have b2 := Nat.mul_le_mul_right (v^5) (show 6≤v^3 from Nat.le_trans (by decide) (Nat.pow_le_pow_left big 3))
  rw [←Nat.pow_add] at b2
  exact Nat.le_trans b0 b2

end BHPT.AtomPrep.PinMerge
