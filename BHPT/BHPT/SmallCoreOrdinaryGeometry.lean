module
public import BHPT.SmallCoreOrdinaryDebit

@[expose] public section

/-! The real previous debit determines both the ordinary risk data
and the affordable uniform choice palette. -/
namespace BHPT.SmallCore
open SlotJoin

namespace OrdinaryDebit
variable {base : Graph w} {zone : List (Fin w)} {K cycles : Nat} (D : OrdinaryDebit base zone K cycles)

noncomputable def paidNeighbors (core : List (Fin w)) (x : Fin w) : List (Fin w) := by
  classical exact core.filter (fun y => decide (D.spent.Adj x y))

theorem paidNeighbors_mem {core : List (Fin w)} {x y : Fin w} :
    y∈D.paidNeighbors core x ↔ y∈core ∧ D.spent.Adj x y := by
  classical simp [paidNeighbors]

theorem paidNeighbors_count (core : List (Fin w)) (nd : core.Nodup) (x : Fin w) :
    (D.paidNeighbors core x).length≤D.spent.degree x :=
  adjacent_label_count _ _ _ (nd.filter _) (fun _ h => (D.paidNeighbors_mem.mp h).2)

/-- Safe neighbors are lost only to a real blacklist or a real debit
at the parent, not to an assumed independent set of edits. -/
theorem safe_neighbor_debit (safe : Graph w) (core banned : List (Fin w)) (nd : core.Nodup)
    (x : Fin w) (safeBase : ∀ a∈core,safe.Adj x a → base.Adj x a) :
    (forestNeighbors safe core x).length≤
      (forestNeighbors D.live (maskForest core banned) x).length+banned.length+D.spent.degree x := by
  have h := safeForest_neighbors safe D.live core banned (D.paidNeighbors core x) x nd (by
    intro a ha no safeEdge
    exact Classical.byContradiction (fun miss =>
      no (D.paidNeighbors_mem.mpr ⟨ha,(debit_missing_iff base D.spent (safeBase a ha safeEdge)).mp miss⟩)))
  exact Nat.le_trans h (Nat.add_le_add_left (D.paidNeighbors_count core nd x) _)

def contactThreshold (K p : Nat) : Nat := if p<10^16 then 0 else p/(100*K)

theorem contactThreshold_cap (K p : Nat) : (2*K)*(contactThreshold K p)≤p/25 := by
  unfold contactThreshold
  split
  · simp
  · let q := p/(100*K)
    have use : q*(100*K)≤p := Nat.div_mul_le_self p _
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    change ((2*K)*q)*25≤p
    have eq : ((2*K)*q)*25=(50*K)*q := by
      calc
        _ = (2*25)*K*q := by ac_rfl
        _ = _ := rfl
    rw [eq,Nat.mul_comm (50*K)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))) use

def banAllowance (K p : Nat) : Nat :=
  if p<10^16 then 2*K*p*p else 200*K*K*p

/-- The two actual blacklist sizes from the paper's double count.
Small p admits removal of the whole tested frontier; at larger p a
single cap reduces the loss to O(K²p). -/
theorem contact_room (core : List (Fin w)) (nd : core.Nodup) (row : List (Edge w))
    (covered : vertices row⊆zone) (cross : ∀ y∈zone,∀ a∈core,base.Adj y a)
    (p : Nat) (past : cycles≤p) (rp : row.length≤p) (K0 : 0<K) :
    (D.contactBan core row (contactThreshold K p)).length≤banAllowance K p := by
  let j := contactThreshold K p
  let B := (D.contactBan core row j).length
  have b := D.contactBan_count core nd row covered cross j
  have smaller := Nat.mul_le_mul (Nat.mul_le_mul_left 2 rp) (Nat.mul_le_mul_left K past)
  have raw : (j+1)*B≤2*K*p*p := by
    have h := Nat.le_trans b smaller
    have eq : (2*p)*(K*p)=2*K*p*p := by ac_rfl
    rwa [eq] at h
  by_cases small : p<10^16
  · have j0 : j=0 := ite_eq_left small
    rw [j0,Nat.zero_add,Nat.one_mul] at raw
    simpa only [banAllowance,ite_eq_left small,B,j] using raw
  · have jx : j=p/(100*K) := ite_eq_right small
    have den0 : 0<100*K := Nat.mul_pos (by decide) K0
    have split := Nat.mod_add_div p (100*K)
    have rem := Nat.mod_lt p den0
    have gt : p<(100*K)*(j+1) := by rw [jx,Nat.mul_succ]; omega
    have both := Nat.mul_le_mul_left (100*K) raw
    have align : (100*K)*(2*K*p*p)=(200*K*K*p)*p := by
      calc
        _ = (100*2)*K*K*p*p := by ac_rfl
        _ = _ := rfl
    rw [align,← Nat.mul_assoc] at both
    have fin : B≤200*K*K*p := by
      by_cases b0 : 0<B
      · have lt := Nat.mul_lt_mul_of_pos_right gt b0
        have comp := Nat.le_of_lt (Nat.lt_of_lt_of_le lt both)
        rw [Nat.mul_comm p B] at comp
        exact Nat.le_of_mul_le_mul_right comp (show 0<p by omega)
      · omega
    simpa only [banAllowance,ite_eq_right small,B,j] using fin

theorem actual_ratio (core banned : List (Fin w)) (nd : core.Nodup) (y : Fin w) (hy : y∈zone)
    (cross : ∀ a∈core,base.Adj y a) (p floor : Nat) (past : cycles≤p) :
    ((unavailableIn D.live (maskForest core banned) y).length:Rat)/(floor:Rat)
      ≤((K*p : Nat):Rat)/(floor:Rat) := by
  have h := D.missing_card (maskForest core banned) (maskForest_nodup nd) y hy
    (fun a ha => cross a (mem_maskForest.mp ha).1)
  have size := Nat.le_trans h (Nat.mul_le_mul_left K past)
  have nonneg : 0≤(floor:Rat)⁻¹ := (by
    by_cases h : floor=0
    · subst floor; simp
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h))))
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) nonneg

/-- Simultaneously supply the local blacklist, safe partner margins,
actual blocked-neighbor density, and fresh frontier when p is small. -/
theorem physical_pool (safe : Graph w) (core other : List (Fin w)) (nd : core.Nodup)
    (row : List (Edge w)) (covered : vertices row⊆zone)
    (cross : ∀ y∈zone,∀ a∈core,base.Adj y a) (p demand cap floor : Nat)
    (past : cycles≤p) (rp : row.length≤p) (K0 : 0<K)
    (parent : Fin w→Prop)
    (safeBase : ∀ x,parent x → ∀ a∈core,safe.Adj x a → base.Adj x a)
    (lost : ∀ x,parent x → D.spent.degree x≤cap)
    (length : demand+other.length+banAllowance K p≤core.length)
    (safeRoom : ∀ x,parent x → demand+other.length+banAllowance K p+cap
      ≤(forestNeighbors safe core x).length) :
    ∃ pool : List (Fin w), pool.Nodup ∧ pool⊆core ∧ demand≤pool.length ∧
      (∀ x,parent x → demand≤(forestNeighbors D.live pool x).length) ∧
      (∀ a∈pool,(blockedRowAt D.live row a).length≤contactThreshold K p) ∧
      (∀ y∈vertices row, ((unavailableIn D.live pool y).length:Rat)/(floor:Rat)
          ≤((K*p : Nat):Rat)/(floor:Rat)) ∧
      (p<10^16 → ∀ y∈vertices row,unavailableIn D.live pool y=[]) ∧
      (∀ a∈pool,a∉other) := by
  let j := contactThreshold K p
  let blocked := D.contactBan core row j
  let bans := other++blocked
  let pool := maskForest core bans
  have paid : blocked.length≤banAllowance K p := D.contact_room core nd row covered cross p past rp K0
  have bl : bans.length≤other.length+banAllowance K p := by
    change (other++blocked).length≤_
    rw [List.length_append]
    omega
  have enough := maskForest_length (banned:=bans) nd
  change core.length≤pool.length+bans.length at enough
  refine ⟨pool,maskForest_nodup nd,(fun _ h => (mem_maskForest.mp h).1),by omega,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h := D.safe_neighbor_debit safe core bans nd x (safeBase x hx)
    change _≤(forestNeighbors D.live pool x).length+bans.length+D.spent.degree x at h
    have a := safeRoom x hx
    have b := lost x hx
    omega
  · exact D.local_room core other row j
  · intro y hy
    exact D.actual_ratio core bans nd y (covered hy) (cross y (covered hy)) p floor past
  · intro small y hy
    have j0 : j=0 := ite_eq_left small
    change unavailableIn D.live (maskForest core (other++D.contactBan core row j)) y=[]
    rw [j0]
    exact D.fresh_mask core other row y hy
  · intro a ha otherHit
    exact (mem_maskForest.mp ha).2 (List.mem_append_left blocked otherHit)

end OrdinaryDebit
end BHPT.SmallCore
