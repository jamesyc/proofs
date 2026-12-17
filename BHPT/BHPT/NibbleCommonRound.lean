module
public import BHPT.NibbleSignedStock
public import BHPT.NibbleMixedTail
public import BHPT.DyadicUnion

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

/-- A local survival/deletion statistic with its true site incidence
and the variance bound needed at the state's common coin law. -/
structure StockWatch (G : Hypergraph v m) (B : Nat) (R : Rat) where
  terms : List (SurvivalTerm v)
  charge : Rat
  charge0 : 0≤charge
  q : TailScale
  row : ∀ x,siteLoad terms x≤charge
  jump : q.scale*((B:Rat)*charge)≤1/2
  variance : 2*q.scale*q.scale*((B:Rat)*R*charge*((List.finRange v).map (siteLoad terms)).sum)≤1/2

/-- A general mixed-statistics test on one common finite resource space.
The scale can differ between first and conditional second exposure. -/
structure MixedWatch (v m : Nat) (B : Nat) (R : Rat) where
  terms : ProductTest v m
  sites : List (Fin v)
  site_nd : sites.Nodup
  covers : ∀ t∈terms,∀ f∈t,f.site∈sites
  bound : Rat
  bound1 : 1≤bound
  degree : Nat
  local_rank : ∀ t∈terms,t.length≤B
  local_degree : ∀ x,count terms (fun t => hasSite t x)≤degree
  boxes : ∀ t∈terms,∀ f∈t,f.Boxed bound
  q₀ : TailScale
  q₁ : TailScale
  jump₀ : q₀.scale*mixedWidth B degree bound≤1/2
  jump₁ : q₁.scale*mixedWidth B degree bound≤1/2
  variance₀ : 2*(q₀.scale*mixedWidth B degree bound)*(q₀.scale*mixedWidth B degree bound)*
      ((sites.length:Rat)*(R+1))≤1/2
  variance₁ : 2*(q₁.scale*mixedWidth B degree bound)*(q₁.scale*mixedWidth B degree bound)*
      ((sites.length:Rat)*(B:Rat)*R)≤1/2

abbrev RoundWatch (G : Hypergraph v m) (B : Nat) (R₀ R₁ : Rat) :=
  Sum (StockWatch G B R₀) (MixedWatch v m B R₁)

def watchScore (S : State G) : RoundWatch G B R₀ R₁→(Address v m→Bool)→Rat
  | .inl w => survivalScore S w.terms
  | .inr w => testScore S w.terms

def watchSlack : RoundWatch G B R₀ R₁→Rat
  | .inl w => w.q.error
  | .inr w => w.q₀.error+w.q₁.error

def watchCost : RoundWatch G B R₀ R₁→Rat
  | .inl w => w.q.loss
  | .inr w => w.q₀.loss+w.q₁.loss

/-- This is a single good outcome for the same round and raw law, not
separate completions for the objective, active support, and stock rows. -/
theorem choose_common_round (S : State G) (p : Address v m→Rat) (law : ∀ a,0≤p a ∧ p a≤1)
    (B : Nat) (b0 : 1≤B) (rank : ∀ e,(G.support e).length≤B)
    (R₀ R₁ : Rat) (r₀ : 0≤R₀) (r₁ : 0≤R₁)
    (read_rate : ∀ x,(((addresses v m).filter fun a => decide (x∈readSites G a)).map p).sum≤R₀)
    (marks : ∀ x,((markedPositions S [x]).map fun e => p (.inl e)).sum≤R₁)
    (zero : ∀ e,(G.support e).all S.active=false → p (.inl e)=0)
    (N K : Nat) (N2 : 2≤N) (T : List (RoundWatch G B R₀ R₁))
    (many : T.length≤N^K)
    (small : ∀ w∈T,watchCost w≤dyadicLoss N K) :
    ∃ ω∈outcomes (addresses v m),∀ t∈T,
      -watchSlack t<watchScore S t ω-expectation p (addresses v m) (watchScore S t) ∧
       watchScore S t ω-expectation p (addresses v m) (watchScore S t)<watchSlack t := by
  apply choose_dyadic p (addresses v m) (fun a _ => law a) N K T
    (watchScore S) watchSlack N2 many
  intro t ht sign
  apply Rat.le_trans _ (small t ht)
  cases t with
  | inl w =>
    exact signed_stock_tail S w.terms p law B R₀ w.charge r₀ w.charge0 w.row
      (fun a => by cases a with | inl e => exact rank e | inr x => exact b0)
      read_rate w.q w.jump w.variance sign
  | inr w =>
    exact mixed_test_tail S w.terms w.sites sign w.site_nd B w.degree b0 rank w.local_rank
      w.local_degree w.covers w.bound w.bound1 w.boxes p law R₁ r₁ marks zero w.q₀ w.q₁
      w.jump₀ w.jump₁ w.variance₀ w.variance₁

end BHPT.Nibble
