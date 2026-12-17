module
public import BHPT.SmallCoreSafeCycle

@[expose] public section

/-! The actual deterministic safe-pair and safe-host-palette theorem
for the Mixed handoff. It does not assert that the regular block
partition or the placement before this interface already exists. -/
namespace BHPT.SmallCore.SafePairs.Native

variable {l n b : Nat}

def consecutiveLayout (cover : l*b≤hostOrder n) : BlockLayout l b n where
  label := fun q => ⟨q.1.val*b+q.2.val,by
    have atEnd := Nat.mul_le_mul_right b (Nat.succ_le_of_lt q.1.isLt)
    rw [Nat.succ_mul] at atEnd
    have h := q.2.isLt
    omega⟩
  injective := by
    intro a c eq
    have coord := congrArg (fun y : Fin (hostOrder n) => y.val) eq
    change a.1.val*b+a.2.val=c.1.val*b+c.2.val at coord
    have al := a.2.isLt
    have cl := c.2.isLt
    have les : a.1.val≤c.1.val := by
      by_cases h : a.1.val≤c.1.val
      · exact h
      · have s : c.1.val+1≤a.1.val := by omega
        have t := Nat.mul_le_mul_right b s
        rw [Nat.add_mul,Nat.one_mul] at t
        omega
    have gre : c.1.val≤a.1.val := by
      by_cases h : c.1.val≤a.1.val
      · exact h
      · have s : a.1.val+1≤c.1.val := by omega
        have t := Nat.mul_le_mul_right b s
        rw [Nat.add_mul,Nat.one_mul] at t
        omega
    have ab : a.1.val=c.1.val := Nat.le_antisymm les gre
    rw [ab] at coord
    exact Prod.ext (Fin.ext ab) (Fin.ext (by omega))

/-- One actual simultaneous choice with all the Mixed §5.2 outputs
needed for the ordinary-forest stage. The same shares are reused
for the active correction and first/second payments. -/
structure MixedPalette (l n b d : Nat)
    (w : Fin (withoutCycle l).edges.length→Rat)
    (lo : ∀ e,0≤w e) (hi : ∀ e,w e≤1) where
  choice : (nativeShares (withoutCycle l) w lo hi).Choice
  safeFirst : ∀ e,choice.safe e→choice.firstFinal e≤(12:Rat)/25
  stock : ∀ x, 53*l≤100*(neighbors (withoutCycle l) choice x).length
  drift : ∀ x,
    let S := nativeShares (withoutCycle l) w lo hi
    let old := (b:Rat)*rowMass (S.row x) S.incBase
    let new := (b:Rat)*rowMass (S.row x) choice.incFinal
    old-(n:Rat)/(10000*(d:Rat))≤new ∧ new≤old+(n:Rat)/(10000*(d:Rat))
  demand : ∀ x,
    let S := nativeShares (withoutCycle l) w lo hi
    (b:Rat)*rowMass ((S.row x).filter choice.second) choice.incFinal ≤
      (14:Rat)/25*((b:Rat)*rowMass (S.row x) S.incBase)+(1:Rat)/100*(n:Rat)
  untouched : ∀ e : Edge l,cycleEdge e→e∉(withoutCycle l).edges
  room : ∀ (L : BlockLayout l b n) (x : Fin l) (used : List (Fin (hostOrder n))),
    10000*used.length<10547*n→
    ∃ y∈L.palette (neighbors (withoutCycle l) choice x), y∉used

theorem eventual_mixed_palette (q d n s l : Nat)
    (qLarge : 10000000≤q) (qSlack : 400*d≤q) (dPos : 0<d) (order : 2*q≤n)
    (smallRemoved : 100*s≤n) (exactOrder : l*evenBlock q n+s=2*n+1)
    (w : Fin (withoutCycle l).edges.length→Rat)
    (lo : ∀ e,0≤w e) (hi : ∀ e,w e≤1) :
    Nonempty (MixedPalette l n (evenBlock q n) d w lo hi) := by
  let G := withoutCycle l
  let S := nativeShares G w lo hi
  obtain ⟨C⟩ := S.choose
  obtain ⟨many,physical,smallBlock,droom,bpos⟩ :=
    eventual_block_geometry d q n s l qLarge qSlack order smallRemoved exactOrder
  have npos : 0<n := by omega
  have safeDegree (x : Fin l) : 53*l≤100*(neighbors G C x).length :=
    native_safe_degree G C many without_cycle_degree x
  refine ⟨⟨C,C.safe_first,safeDegree,?_,?_,?_,?_⟩⟩
  · intro x
    exact scaled_drift C _ n d dPos droom x
  · intro x
    exact demand_scale C _ n smallBlock (by omega) npos x
  · intro e h isAllowed
    exact (without_cycle_mem e).mp isAllowed h
  · intro L x used enough
    exact L.room_after_forbidden _ (unique_neighbors G C x) used enough physical (safeDegree x)

end BHPT.SmallCore.SafePairs.Native
