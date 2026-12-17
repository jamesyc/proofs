module
public import BHPT.AtomTagGeometry
public import BHPT.PinGroupRead
public import BHPT.AtomReadProducts

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g m : Nat}

def PinName.uses (p : PinName v g) : TerminalMoments.Address v g→Bool
  | .inl e => decide (p.edge=e)
  | .inr (i,z) => decide (p.guest=i ∧ p.tip=z)

/-- A token's physical proxy is within one incidence step of its
actual resource: no extra distance for a physical edge, one step
from the hub to the guest name for its slot. -/
theorem port_proxy_near (home : Fin g→Fin v→Prop) (p : PinName v g)
    (bound : home p.guest p.host) (a : TerminalMoments.Address v g) (use : p.uses a=true) :
    PairWithin (hubIncidence home) 1 p.pair (atomPair a) := by
  cases a with
  | inl e =>
    have h : p.edge=e := of_decide_eq_true use
    subst e
    by_cases t : p.host.val<p.tip.val
    · apply Or.inl
      simpa only [PinName.pair,atomPair,PinName.edge,Edge.ofDistinct,dite_eq_left t,Edge.low,Edge.high] using
        (show Within (hubIncidence home) 1 (.inl p.host) (.inl p.host) ∧
          Within (hubIncidence home) 1 (.inl p.tip) (.inl p.tip) from
          ⟨radius_self _ _ _,radius_self _ _ _⟩)
    · apply Or.inr
      simpa only [PinName.pair,atomPair,PinName.edge,Edge.ofDistinct,dite_eq_right t,Edge.low,Edge.high] using
        (show Within (hubIncidence home) 1 (.inl p.host) (.inl p.host) ∧
          Within (hubIncidence home) 1 (.inl p.tip) (.inl p.tip) from
          ⟨radius_self _ _ _,radius_self _ _ _⟩)
  | inr iz =>
    obtain ⟨i,z⟩ := iz
    have e : p.guest=i ∧ p.tip=z := of_decide_eq_true use
    change (Within (hubIncidence home) 1 (.inl p.host) (.inr i) ∧
      Within (hubIncidence home) 1 (.inl p.tip) (.inl z)) ∨ _ 
    rw [←e.1,←e.2]
    exact .inl ⟨⟨[.inr p.guest],⟨bound,rfl⟩,by simp⟩,radius_self _ _ _⟩

def actualPortCopies (tag : Fin m→PinName v g) (a : TerminalMoments.Address v g) : List (Fin m) :=
  (List.finRange m).filter fun x => (tag x).uses a

noncomputable def actualGroupRead (tag : Fin m→PinName v g)
    {n : Nat} {scope : Fin m→Bool} (P : DyadicPlan (fun u => pinLine (tag u)) n scope)
    (d : Nat) (a : TerminalMoments.Address v g×Bool) : ReadTerm (PlanAddress m) where
  addresses := groupReadSet (fun u => pinLine (tag u)) n d (actualPortCopies tag a.1)
  eval := groupStatus P d (actualPortCopies tag a.1) a.2
  reads := group_status_reads P d (actualPortCopies tag a.1) a.2

theorem actual_group_cones_disjoint (tag : Fin m→PinName v g) (home : Fin g→Fin v→Prop)
    (homes : ∀ u,home (tag u).guest (tag u).host)
    {n : Nat} {scope : Fin m→Bool} (P : DyadicPlan (fun u => pinLine (tag u)) n scope)
    (d : Nat) (a b : TerminalMoments.Address v g×Bool)
    (far : ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2) (atomPair a.1) (atomPair b.1)) :
    ∀ p∈(actualGroupRead tag P d b).addresses,p∉(actualGroupRead tag P d a).addresses := by
  let Q := actualProjection tag home homes
  intro p pb pa
  obtain ⟨x,hx,xR⟩ := List.mem_flatMap.mp pa
  obtain ⟨y,hy,yR⟩ := List.mem_flatMap.mp pb
  have xUse := (List.mem_filter.mp hx).2
  have yUse := (List.mem_filter.mp hy).2
  have u := Q.read_cone (plan_read_mem.mp xR).2
  have w := pair_reverse Q.symmetric (Q.read_cone (plan_read_mem.mp yR).2)
  have q := pair_join u w
  have ar := pair_reverse Q.symmetric (port_proxy_near home _ (homes x) _ xUse)
  have br := port_proxy_near home _ (homes y) _ yUse
  have spread := pair_join (pair_join ar q) br
  have eq : 1+(2*(n*(d+1))+2*(n*(d+1)))+1=4*(n*(d+1))+2 := by omega
  exact far (eq ▸ spread)

/-- Conditional on the frozen protection lengths and initial
coloring, every finite list of distinct far actual tags has the
exact multi-round product law, not merely the first two moments. -/
theorem actual_group_product (tag : Fin m→PinName v g) (home : Fin g→Fin v→Prop)
    (homes : ∀ u,home (tag u).guest (tag u).host)
    {n : Nat} {scope : Fin m→Bool} (P : DyadicPlan (fun u => pinLine (tag u)) n scope)
    (d : Nat) (s : Rat) (A : List (TerminalMoments.Address v g×Bool))
    (far : A.Pairwise fun a b => ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2) (atomPair a.1) (atomPair b.1)) :
    expectation (planProb s) (planAddresses m n) (productValue (A.map (actualGroupRead tag P d))) =
      ((A.map (actualGroupRead tag P d)).map (fun t => expectation (planProb s) (planAddresses m n) t.eval)).prod := by
  apply disjoint_product_many _ _ (plan_addresses_nodup _ _)
  · intro p hp
    obtain ⟨T,hT,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hT
    exact group_read_sub mem
  · exact List.pairwise_map.mpr (far.imp (fun {a b} h => actual_group_cones_disjoint tag home homes P d a b h))

end BHPT.AtomPrep.PinMerge
