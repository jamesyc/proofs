module
public import BHPT.PathCaseNativeScale
public import BHPT.SmallCorePay

@[expose] public section

/-! Reserve randomness is paid per actual guest/host/physical star.
The original census contains no job tokens, and read words with any
reserve-coordinate hit are charged with multiplicity. -/
namespace BHPT.AtomPrep.BulkStar
open BHPT.Nibble BHPT.Binary BHPT.SmallCore BHPT.Coins
variable {v g j : Nat}

def tokens : BulkStar v g→List (BulkSite v g j)
  | .row i => (List.finRange v).map (freeSlotToken j i)
  | .column y => (List.finRange g).map fun i => freeSlotToken j i y
  | .physical y => ((Edge.complete v).filter fun e => backupTouches e y).map (physicalToken j)

theorem mem_tokens (s : BulkStar v g) (x : BulkSite v g j) :
    x∈s.tokens ↔ s.admits x := by
  cases s with
  | row i => simp [tokens,admits,eq_comm]
  | column y => simp [tokens,admits,eq_comm]
  | physical y =>
    simp only [tokens,admits,List.mem_map,List.mem_filter,Edge.mem_complete,true_and]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem tokens_nd (s : BulkStar v g) : (s.tokens (j:=j)).Nodup := by
  cases s with
  | row i => exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e => h (free_slot_token_inj e).2))
  | column y => exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e => h (free_slot_token_inj e).1))
  | physical y => exact List.pairwise_map.mpr (((Edge.complete_nodup _).filter _).imp
      (fun h e => h (physical_token_inj e)))

theorem token_limit (s : BulkStar v g) (g2 : g≤2*v) : (s.tokens (j:=j)).length≤2*v := by
  cases s with
  | row i => simp only [tokens,List.length_map,List.length_finRange]; omega
  | column y => simpa only [tokens,List.length_map,List.length_finRange] using g2
  | physical y =>
    have e : (fun e => backupTouches e y) = Graph.incident y := by
      funext e
      unfold backupTouches Graph.incident
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact or_congr Eq.comm Eq.comm
    rw [tokens,List.length_map,e]
    change (Edge.graphComplete v).degree y≤2*v
    rw [complete_degree]
    omega

end BHPT.AtomPrep.BulkStar

namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.SmallCore
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

def reserveStarCount (ω : BulkSite v g j → Bool) (s : BulkStar v g) : Nat :=
  (s.tokens.countP fun x => !ω x)

theorem star_count_universe (ω : BulkSite v g j → Bool) (s : BulkStar v g) :
    reserveStarCount ω s = ((List.finRange _ : List (BulkSite v g j)).countP
      fun x => (s.tokens (j:=j)).contains x && !ω x) := by
  classical
  simp only [reserveStarCount,List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (s.tokens_nd.filter _) ((List.nodup_finRange _).filter _)).mpr
  intro x
  simp only [List.mem_filter,s.mem_tokens,List.mem_finRange,true_and,
    Bool.and_eq_true,List.contains_iff_mem]

theorem reserve_hit_bound (W : BulkVacancy S) {d : Nat} (h : W.Bound d)
    (ω : BulkSite v g j→Bool) (Z : Rat) (Z0 : 0≤Z)
    (cap : ∀ s,(reserveStarCount ω s:Rat)≤Z) :
    (W.terms.countP (fun t => t.any fun x => !ω x):Rat)≤(d:Rat)*(d:Rat)*Z := by
  let stock (s : BulkStar v g) := (s.tokens (j:=j)).filter fun x => !ω x
  let X := W.cover.flatMap stock
  have sub : ∀ t∈W.terms,(t.any fun x => !ω x)=true → BulkVacancy.affected X t=true := by
    intro t ht e
    obtain ⟨x,m,q⟩ := List.any_eq_true.mp e
    obtain ⟨s,hs,hs'⟩ := h.covered t ht x m
    exact List.any_eq_true.mpr ⟨x,List.mem_flatMap.mpr ⟨s,hs,
      List.mem_filter.mpr ⟨(s.mem_tokens x).mpr hs',q⟩⟩,decide_eq_true m⟩
  have subN : (W.terms.countP (fun t => t.any fun x => !ω x))≤count W.terms (BulkVacancy.affected X) := by
    have e : ∀ L : List (List (BulkSite v g j)), L⊆W.terms →
        L.countP (fun t => t.any fun x => !ω x)≤count L (BulkVacancy.affected X) := by
      intro L s
      induction L with
      | nil => exact Nat.le_refl _
      | cons x R ih =>
        have a := ih (fun z h => s (List.mem_cons_of_mem _ h))
        change _≤((x::R).filter (BulkVacancy.affected X)).length
        rw [←List.countP_eq_length_filter,List.countP_cons,List.countP_cons]
        unfold count at a
        rw [←List.countP_eq_length_filter] at a
        cases h0 : x.any (fun z => !ω z)
        · cases h1 : BulkVacancy.affected X x <;> (try simp only [Bool.false_eq_true,ite_false,ite_true]) <;> omega
        · have h1 := sub x (s (List.mem_cons_self ..)) h0
          simp only [h1,ite_true]
          omega
    exact e _ (List.Subset.refl _)
  have hcap : (X.length:Rat)≤(d:Rat)*Z := by
    rw [show X.length=((W.cover.map fun s => (stock s).length).sum) by
      simp [X,List.length_flatMap]]
    have e : ∀ L : List (BulkStar v g), (((L.map fun s => (stock s).length).sum):Rat)≤(L.length:Rat)*Z := by
      intro L
      induction L with
      | nil => simp
      | cons s L ih =>
        change (((stock s).length+(L.map fun t => (stock t).length).sum:Nat):Rat)≤
          ((L.length+1:Nat):Rat)*Z
        rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
        have b : ((stock s).length:Rat)≤Z := by
          rw [←List.countP_eq_length_filter]
          exact cap s
        have d := rat_add_le b ih
        grind
    exact Rat.le_trans (e _) (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h.stars) Z0)
  have b := Nat.le_trans subN (W.affected_count h X)
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr b)
  rw [Rat.natCast_mul]
  have u := Rat.mul_le_mul_of_nonneg_right hcap (Rat.natCast_nonneg (a:=d))
  simpa only [Rat.mul_assoc,Rat.mul_comm Z (d:Rat)] using u

end BHPT.PathCase.NativeSplit
