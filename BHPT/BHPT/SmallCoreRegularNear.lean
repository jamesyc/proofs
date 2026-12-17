module
public import BHPT.SmallCoreRegularFar

@[expose] public section

/-! Near-bin removal uses literal leaf piles, not an edge-size proxy:
the large extra really can pay its outgoing primary incidence. -/
namespace BHPT.SmallCore.Regular
open DiffuseOwner
variable {F : Family g} {m n κ R T : Nat} {δ β : Rat}

/-- All vertices are eligible for this test, including the conventional
single-site representative of a one-edge tree. -/
def tall (F : Family g) (n : Nat) (i : Fin g) : Bool :=
  (List.finRange (F i).order).any (fun u => decide (n≤10*tipCount (F i) u))

theorem tall_iff (F : Family g) (n : Nat) (i : Fin g) :
    tall F n i=true ↔ ∃ u,n≤10*tipCount (F i) u := by simp [tall,List.any_eq_true]

theorem tall_size (F : Family g) (n : Nat) (i : Fin g) (h : tall F n i=true) :
    n≤10*sizes F i := by
  obtain ⟨u,w⟩ := (tall_iff F n i).mp h
  refine Nat.le_trans w (Nat.mul_le_mul_left _ ?_)
  unfold sizes tipCount withheldLeaves leafSpokes spokes Tree.size
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)

def flagged (F : Family g) (n : Nat) (W : FirstRoster (sizes F) m)
    (D : List (Fin g)) := D++W.extras.filter (tall F n)

def primary (F : Family g) (W : FirstRoster (sizes F) m) : Family (m+1) :=
  fun x => F (W.first x)

structure Near (F : Family g) (D : List (Fin g)) (n m R κ : Nat) (δ β : Rat) (p : Nat) where
  origins : FirstRoster (sizes F) m
  large : ∀ x,κ*n<κ*sizes F (origins.first x)+n
  few : origins.extras.length≤2*(m+1)/κ+3
  pairs : ∀ e∈origins.extras,tall F n e=true →
    ((List.finRange g).filter (fun i => decide (slot F m i=slot F m e))).Perm
      [origins.first (slot F m e),e]
  plan : Layout (primary F origins) F (flagged F n origins D) n R δ β p (fun _ => true)

theorem near_layout (s : SortedInput F n m) (D : List (Fin g))
    (cap : ∀ i,i∉D→(F i).coreExcess≤T) (stock : 4*T+1≤coreBudget n R)
    {p d : Nat} (r : Room n m R δ β p d)
    (k0 : 10≤κ) (sparse : D.length+(2*(m+1)/κ+3)≤d)
    (x : Fin (m+1)) (high : 2*(κ*n)<κ*load F m x+n) :
    Nonempty (Near F D n m R κ δ β p) := by
  obtain ⟨W,large⟩ := exists_near_first_roster (sizes F) n κ (by omega)
    s.sorted s.bounded s.upper s.bins x high
  have few := W.extra_count n κ (by omega) s.upper large s.one
  let U := flagged F n W D
  have bound : U.length≤d := by
    rw [show U=D++W.extras.filter (tall F n) from rfl,List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.le_trans (List.length_filter_le _ _) few) D.length) sparse
  have ready : Accepted (primary F W) n R (kept F m U) := by
    constructor
    · intro y _
      apply half
      have lo := large y
      change n≤2*sizes F (W.first y)
      apply Nat.le_of_not_gt
      intro bad
      have a := Nat.mul_le_mul_left κ (show 2*sizes F (W.first y)≤n by omega)
      rw [Nat.mul_left_comm] at a
      have b := Nat.mul_le_mul_right n k0
      omega
    · intro y _
      exact Nat.le_trans (s.bounded (W.first y)) (by omega)
    · intro y h
      have notin : W.first y∉D :=
        fun he => (kept_iff F m U y).mp h _ (W.in_bin y) (List.mem_append_left _ he)
      have actual := cap (W.first y) notin
      unfold Tree.coreExcess at actual
      change (F (W.first y)).coreCount≤_
      omega
  obtain ⟨A⟩ := prepare r.scale _ _ ((List.nodup_finRange _).filter _) ready
  obtain ⟨many,ok⟩ := r.supply F _ bound
  obtain ⟨c,u,f⟩ := A.near r.scale β r.thin r.tiny many _ ok
  obtain ⟨bank⟩ := c.bank r.thin
  exact ⟨⟨W,large,few,fun e he ht => W.large_extra_pair n κ k0 s.upper s.bins
    s.sorted large e he (tall_size _ _ _ ht),⟨A,c,bank,u,f⟩⟩⟩

namespace Near
variable {D : List (Fin g)} {p : Nat} (A : Near F D n m R κ δ β p)

theorem unpaired (i : Fin g) (e : i∈A.origins.extras)
    (keep : slot F m i∈kept F m (flagged F n A.origins D)) :
    ∀ u,10*tipCount (F i) u<n := by
  intro u
  apply Nat.lt_of_not_ge
  intro ge
  have inU := List.mem_append_right D
    (List.mem_filter.mpr ⟨e,(tall_iff F n i).mpr ⟨u,ge⟩⟩)
  exact (kept_iff _ _ _ _).mp keep i rfl inU

theorem paired (x : Fin (m+1))
    (out : x∈excluded F m (flagged F n A.origins D)) (small : x∉excluded F m D) :
    ∃ e∈A.origins.extras,(∃ u,n≤10*tipCount (F e) u) ∧
      ((List.finRange g).filter (fun i => decide (slot F m i=x))).Perm
        [A.origins.first x,e] := by
  obtain ⟨e,m,h⟩ := (excluded_iff _ _ _ x).mp out
  rcases List.mem_append.mp m with d|ex
  · exact False.elim (small ((excluded_iff _ _ _ x).mpr ⟨e,d,h⟩))
  · obtain ⟨extra,t⟩ := List.mem_filter.mp ex
    subst x
    exact ⟨e,extra,(tall_iff _ _ _).mp t,A.pairs e extra t⟩
end Near
end BHPT.SmallCore.Regular
