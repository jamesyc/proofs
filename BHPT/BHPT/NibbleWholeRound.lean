module
public import BHPT.NibbleDyadicWatch
public import BHPT.NibbleRoundCompletion

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

abbrev TrackedRow (v m : Nat) := Fin v×(Fin m→Rat)

structure WholeRoundInput (G : Hypergraph v m) (S : State G) (B : Nat) (s : Rat)
    (ι : Type) (Rows : List (TrackedRow v m)) (Labels : List ι)
    (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (N K : Nat) (rowNoise supportNoise testNoise : Rat) where
  row : TrackedRow v m → StockWatch G B (2*(1-s))
  supp : ι → StockWatch G B (2*(1-s))
  mixed : ι → MixedWatch v m B (1-s)
  rowTerms' : ∀ r∈Rows,(row r).terms=rowTerms S r.1 r.2
  suppTerms : ∀ j∈Labels,(supp j).terms=activeTerms (U j)
  mixedTerms : ∀ j∈Labels,(mixed j).terms=freezeTest S (T j)
  row_cost : ∀ r∈Rows,(row r).q.loss≤dyadicLoss N K
  supp_cost : ∀ j∈Labels,(supp j).q.loss≤dyadicLoss N K
  mixed_cost : ∀ j∈Labels,(mixed j).q₀.loss+(mixed j).q₁.loss≤dyadicLoss N K
  row_slack : ∀ r∈Rows,(row r).q.error≤rowNoise
  supp_slack : ∀ j∈Labels,(supp j).q.error≤supportNoise
  mixed_slack : ∀ j∈Labels,(mixed j).q₀.error+(mixed j).q₁.error≤testNoise
  size : Rows.length+2*Labels.length≤N^K


namespace WholeRoundInput

variable {S : State G} {B : Nat} {s : Rat} {ι : Type}
    {Rows : List (TrackedRow v m)} {Labels : List ι} {T : ι→ProductTest v m} {U : ι→List (Fin v)}
    {N K : Nat} {r u f : Rat}

def watches (I : WholeRoundInput G S B s ι Rows Labels T U N K r u f) :
    List (RoundWatch G B (2*(1-s)) (1-s)) :=
  (Rows.map fun row => Sum.inl (I.row row))++
    (Labels.map fun j => Sum.inl (I.supp j))++
    (Labels.map fun j => Sum.inr (I.mixed j))

theorem watches_size (I : WholeRoundInput G S B s ι Rows Labels T U N K r u f) :
    I.watches.length≤N^K := by
  simp only [watches,List.length_append,List.length_map]
  have h := I.size
  omega

theorem watches_cost (I : WholeRoundInput G S B s ι Rows Labels T U N K r u f) :
    ∀ w∈I.watches,watchCost w≤dyadicLoss N K := by
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact I.row_cost r hr
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact I.supp_cost j hj
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact I.mixed_cost j hj

end WholeRoundInput

theorem whole_round_on_tape (S : State G) (B N K : Nat)
    (s : Rat) (s0 : 0<s)
    (mark : Fin m→Rat) (law : ∀ e,0≤mark e ∧ mark e≤1)
    (cap : ∀ x,((markedPositions S [x]).map mark).sum≤1-s)
    (Rows : List (TrackedRow v m)) (Labels : List ι)
    (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (rNoise uNoise tNoise rBias tBias : Rat)
    (I : WholeRoundInput G S B s ι Rows Labels T U N K rNoise uNoise tNoise)
    (rowMean : ∀ r∈Rows, Box (expectation (roundLaw S mark s) (addresses v m)
      (survivalScore S (rowTerms S r.1 r.2))-s^(B-1)*rowStock S r.1 r.2) rBias)
    (testMean : ∀ j∈Labels,Box (expectation (roundLaw S mark s) (addresses v m)
      (testScore S (freezeTest S (T j)))-referenceTest (freezeTest S (T j))) tBias)
    (ω : Address v m→Bool)
    (done : ∀ t∈I.watches,
      -watchSlack t<watchScore S t ω-expectation (roundLaw S mark s) (addresses v m) (watchScore S t) ∧
      watchScore S t ω-expectation (roundLaw S mark s) (addresses v m) (watchScore S t)<watchSlack t) :
      (∀ r∈Rows,Box (survivalScore S (rowTerms S r.1 r.2) ω-s^(B-1)*rowStock S r.1 r.2) (rNoise+rBias)) ∧
      (∀ j∈Labels, (activeOn (step S (rawRound ω).1 (rawRound ω).2) (U j):Rat) ≤
        s*(activeOn S (U j):Rat)+uNoise ∧
        Box (referenceTest (freezeTest (step S (rawRound ω).1 (rawRound ω).2) (T j))-
          referenceTest (freezeTest S (T j))) (tNoise+tBias)) := by
  let p := roundLaw S mark s
  let all := I.watches
  refine ⟨?_,?_⟩
  · intro r hr
    have rmem : Sum.inl (I.row r)∈all := List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨r,hr,rfl⟩))
    obtain ⟨dn,up⟩ := done _ rmem
    change -(I.row r).q.error <
      survivalScore S (I.row r).terms ω-expectation p (addresses v m) (survivalScore S (I.row r).terms) at dn
    change survivalScore S (I.row r).terms ω-expectation p (addresses v m) (survivalScore S (I.row r).terms) <
      (I.row r).q.error at up
    rw [I.rowTerms' r hr] at dn up
    have h := I.row_slack r hr
    have first : Box (survivalScore S (rowTerms S r.1 r.2) ω-
        expectation p (addresses v m) (survivalScore S (rowTerms S r.1 r.2))) rNoise := by
      exact ⟨by grind,by grind⟩
    have q := first.add (rowMean r hr)
    exact ⟨by have h := q.1; grind,by have h := q.2; grind⟩
  · intro j hj
    have umem : Sum.inl (I.supp j)∈all := List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j,hj,rfl⟩))
    have xm := (done _ umem).2
    change survivalScore S (I.supp j).terms ω-expectation p (addresses v m) (survivalScore S (I.supp j).terms)
      <(I.supp j).q.error at xm
    rw [I.suppTerms j hj,active_mean S (U j) mark s s0 law cap,active_score S (U j) ω] at xm
    have cap := I.supp_slack j hj
    refine ⟨by change ((activeOn (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) (U j)):Rat)≤_; grind,?_⟩
    have zmem : Sum.inr (I.mixed j)∈all := List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    obtain ⟨lo,hi⟩ := done _ zmem
    change -((I.mixed j).q₀.error+(I.mixed j).q₁.error) <
      testScore S (I.mixed j).terms ω-expectation p (addresses v m) (testScore S (I.mixed j).terms) at lo
    change testScore S (I.mixed j).terms ω-expectation p (addresses v m) (testScore S (I.mixed j).terms) <
      (I.mixed j).q₀.error+(I.mixed j).q₁.error at hi
    rw [I.mixedTerms j hj] at lo hi
    have hs := I.mixed_slack j hj
    have noise : Box (testScore S (freezeTest S (T j)) ω-expectation p (addresses v m)
      (testScore S (freezeTest S (T j)))) tNoise :=
      ⟨by grind,by grind⟩
    have sum := noise.add (testMean j hj)
    have eq : (testScore S (freezeTest S (T j)) ω-
        expectation p (addresses v m) (testScore S (freezeTest S (T j))))+
        (expectation p (addresses v m) (testScore S (freezeTest S (T j)))-
          referenceTest (freezeTest S (T j))) =
          testScore S (freezeTest S (T j)) ω-referenceTest (freezeTest S (T j)) := by grind
    rw [eq,read_test_next S (T j) ω] at sum
    exact sum

/-- One common sample simultaneously preserves every tracked row, lowers
every live support count, and advances every actual mixed score. The
unconditional tail rule is realized before reading the next matching
state, so the three estimates do not call separate matching samples. -/
theorem pay_whole_round (S : State G) (B N K : Nat) (B1 : 1≤B) (N2 : 2≤N)
    (rank : ∀ e,(G.support e).length=B)
    (s : Rat) (s0 : 0<s) (s1 : s≤1)
    (mark : Fin m→Rat) (law : ∀ e,0≤mark e ∧ mark e≤1)
    (zero : ∀ e,(G.support e).all S.active=false → mark e=0)
    (cap : ∀ x,((markedPositions S [x]).map mark).sum≤1-s)
    (Rows : List (TrackedRow v m)) (Labels : List ι)
    (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (rNoise uNoise tNoise rBias tBias : Rat)
    (I : WholeRoundInput G S B s ι Rows Labels T U N K rNoise uNoise tNoise)
    (rowMean : ∀ r∈Rows, Box (expectation (roundLaw S mark s) (addresses v m)
      (survivalScore S (rowTerms S r.1 r.2))-s^(B-1)*rowStock S r.1 r.2) rBias)
    (testMean : ∀ j∈Labels,Box (expectation (roundLaw S mark s) (addresses v m)
      (testScore S (freezeTest S (T j)))-referenceTest (freezeTest S (T j))) tBias) :
    ∃ ω∈outcomes (addresses v m),
      (∀ r∈Rows,Box (survivalScore S (rowTerms S r.1 r.2) ω-s^(B-1)*rowStock S r.1 r.2) (rNoise+rBias)) ∧
      (∀ j∈Labels, (activeOn (step S (rawRound ω).1 (rawRound ω).2) (U j):Rat) ≤
        s*(activeOn S (U j):Rat)+uNoise ∧
        Box (referenceTest (freezeTest (step S (rawRound ω).1 (rawRound ω).2) (T j))-
          referenceTest (freezeTest S (T j))) (tNoise+tBias)) := by
  let p := roundLaw S mark s
  obtain ⟨ω,hω,done⟩ := choose_common_round S p (calibrated_law S mark s s0 law cap) B B1
    (fun e => Nat.le_of_eq (rank e))
    (2*(1-s)) (1-s) (by grind) (by grind) (fun x => calibrated_read_rate S mark s x s0 law zero cap)
    cap zero N K N2 I.watches I.watches_size I.watches_cost
  exact ⟨ω,hω,whole_round_on_tape S B N K s s0 mark law cap Rows Labels T U
    rNoise uNoise tNoise rBias tBias I rowMean testMean ω done⟩

end BHPT.Nibble
