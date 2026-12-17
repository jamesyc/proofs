module
public import BHPT.SmallCoreDebrisLedger
public import BHPT.SmallCoreNativeSpecialDispatch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Assisted Paper
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}


variable (U Z) in
structure SpecialRates (d k : Nat) where
  q : binQuota n (sort_family U.regular) m D
  input : SortedInput (sort_family U.regular) n m
  hp : p=passive (totalEdges U.ordinary) n
  host : m+1+p=2*n+1
  n0 : 0<n
  cut : 1≤lowTh R n
  ss : 10*spare≤n
  thin : 100*Z.fringeLabels.length≤n
  beta : 30*β≤1
  size : n≤k
  width : k+64*I*p≤Z.regLabels.length
  ratio : 3≤d

namespace SpecialRates
variable {d k t : Nat} {r : RosterSource (sort_family U.regular) G}
   (M : SpecialRates U Z d k) (Q : Z.PartyQueue r U.giantNames t k)
   (J : Z.DebrisLedger r d k) (P : List (Z.Party t)) (eq : (P.map Party.i).Perm Q.list)
   (L : Party.March Z J.E P)

theorem reference (s : SortedInput (sort_family U.regular) n m) (n0 : 0<n) :
    Nonempty (Fin U.count) := by
  have low := s.lower
  cases h : U.count with
  | zero =>
    have z : ∀ {a : Nat} (F : Family a), a=0 → totalEdges F=0 := by
      intro a F e
      subst a
      simp [totalEdges,Series]
    rw [z _ h] at low
    exact False.elim (Nat.not_lt_of_ge low (Nat.mul_pos (by omega) n0))
  | succ a => exact ⟨⟨0,by omega⟩⟩

variable {lo : ∀ x,0≤Z.terminalBase x} {hi : ∀ x,Z.terminalBase x≤1}
    {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
    {B : PhysicalOrdinaryInput U J.pool}
    (A : Z.NativeLowPhases C B (lowTh R n) (lowTh R n) (lowTh R n)
      (J.E++Party.spent P) Z.exceptionalLabels)

include M eq L in
theorem construct : Nonempty (A.CourtInput r d) := by
  obtain ⟨i⟩ := reference M.input M.n0
  have ss := M.ss
  have small : spare≤n := by omega
  let Y := A.giantCrowns i M.cut small
  have ids : Y.map Crown.guest = U.giantNames := A.giantCrowns_names _ _ _
  have together := eq.append_left U.giantNames
  have distinct : (Y.map Crown.guest++P.map Party.i).Nodup := by
    rw [ids];exact together.nodup_iff.mpr Q.unique
  have pivots (x) (xm : x∈excluded (sort_family U.regular) m D) :
      (∃ i∈Y.map Crown.guest,slot (sort_family U.regular) m i=x) ∨
      (∃ i∈P.map Party.i,slot (sort_family U.regular) m i=x ∧ tall (sort_family U.regular) n i=true) := by
    rw [ids]
    rcases Q.pivots x xm with g|⟨a,am,h⟩
    · exact .inl g
    exact .inr ⟨a,eq.mem_iff.mpr am,h⟩
  let J' : Z.Front spare t := ⟨J.O,P,Y,J.limit.outside,distinct,
    A.giantCrowns_stock _ _ _ ss,A.giantCrowns_pairwise _ _ _,pivots⟩
  have names : J'.roster.Perm (Z.specialRoster r) := by
    change (Y.map Crown.guest++P.map Party.i++J.O.flatMap LeafGroup.ids).Perm _
    rw [ids]
    exact (together.append J.names).trans Q.all
  have old : (A.specialBase.map Subtype.val).Perm
      ((J'.court.groups.flatMap LeafGroup.old).map Subtype.val) := by
    apply List.Perm.trans (A.giantCrowns_paid i M.cut small)
    apply List.Perm.trans _ (J'.paid.map Subtype.val)
    simp only [List.map_append]
    exact (J.old.append_right _).append_right _
  have prices : J'.Prices A.paid d k := by
    refine ⟨J.limit,L.demand,?_,?_,M.size,?_,?_,M.ratio,M.input⟩
    · intro y yd
      exact (A.donor_paid_rate L.stage (fun _ h => h) (Z.dedicated_sub_donors yd)
        (by omega) M.cut).2 (fun h => Z.high_outside_dedicated h yd)
    · intro a am free
      exact Q.extras _ (eq.mem_iff.mp (List.mem_map_of_mem am)) free
    · intro y ym
      have room := M.width
      conv at room => lhs; rw [M.hp]
      by_cases z : y∈Z.exceptionalLabels
      · exact Nat.le_trans (Nat.add_le_add_left (A.zone_paid_rate L.stage (fun _ h => h) z) _) room
      have zero := A.off_high_empty L.stage (outer_fringe ym)
        (fun h => Z.primary_outside_outer h ym) z (fun h => Z.high_outside_outer h ym)
      rw [zero,List.length_nil];omega
    · have h := Z.regular_cover_count.trans M.host
      have thin := M.thin
      omega
  exact ⟨⟨M.q,J'.court,k,J'.names.trans names,old,J'.protect,prices.out,prices.sides,prices.cap⟩⟩

include M in
theorem realize (Q : Z.PartyQueue r U.giantNames t k) (J : Z.DebrisLedger r d k) (t0 : 0<t) :
    Nonempty (Z.SpecialConstruction U r d) := by
  obtain ⟨P,eq,⟨L⟩⟩ := Q.prepare J M.input M.n0 t0
  refine ⟨⟨J.E++Party.spent P,J.pool,L.stage,J.splice P,?_,?_⟩⟩
  · rw [←M.hp]; exact J.rows
  intro lo hi C B A
  obtain ⟨K⟩ := M.construct Q J P eq L A
  exact K.finish (fun _ h => h) M.input M.host M.thin M.ss M.beta

end SpecialRates
end BHPT.SmallCore.Regular.Layout
