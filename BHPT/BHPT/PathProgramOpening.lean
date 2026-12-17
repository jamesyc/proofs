module
public import BHPT.PathProgramFrame
public import BHPT.PathChestOpeningPrice
public import BHPT.PathCaseAPinStock

@[expose] public section

/-! The integer opening schedule, parity ledger, and sampled roster
are one object. Only the crop list is allowed to depend on the
actual exceptional guests. -/
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge Coins Nibble TerminalMoments
variable {g n c d h k w K l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
variable (U : Orders c d h)

theorem path_rows_small : 32768*c*U.rows n≤hostOrder n := by
  have t := U.constants
  have a := U.monotone
  have p : 32768*c≤U.v := by omega
  exact Nat.le_trans (Nat.mul_le_mul_right (U.rows n) p) (Nat.mul_div_le (hostOrder n) U.v)

def pathOpeningCutoff (w K k : Nat) (G ζ ε π : Rat) :=
  max U.threshold (max (Program.pathFrameCutoff w K c k G ζ ε π)
    (pathDegreeSparseCutoff (2*prepCoeff w K) 10 (U.v:Rat) 1))

structure PathOpening (P : (i : Fin g)→BarePacking (F i))
    (n w K l k : Nat) (G ζ ε π : Rat) where
  deck : Deck P c n (U.rows n) (U.slack n)
  S : Program deck.batch K w l (hostOrder n)
  X : S.D.Scaffold (hostOrder n)
  Z : PocketMerge
  frame : S.PathFrame X Z k G ζ ε π
  J : RosterJointBook X.hub n (admissionLimit (2*hubQuota w K (hostOrder n)))
      (primaryMin c) (primaryMax c) (rosterLoadProfile X.hub n (Nat.succ_pos _))
  regular : J.RegularSources
  high : 2≤baseCut w K (hostOrder n)
  few : J.badGuests.length≤U.rows n
  rows : Groups g
  first : rows.first.length=U.middle n
  second : rows.second.length=U.long n
  third : rows.third.length=U.short n
  keep : deck.Use J.badGuests rows
  C : Plans deck.source
  ok : ∀ i,(S.plans i).Allowed (C i)
  counts : deck.Quotas rows C
  edges : debit C=U.pathEdges n
  big : U.threshold≤n

theorem path_opening {G ζ ε π : Rat} (e0 : 0<ε) (p : 0<π) (s : NormalStock n F)
    (c0 : 0<c) (wC : 1944*c≤w) (l0 : 1≤l) (k0 : 0<K) (capacity : minAtomSize w l≤K)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathOpeningCutoff U w K k G ζ ε π≤n) :
    Nonempty (PathOpening U P n w K l k G ζ ε π) := by
  obtain ⟨big,frame,key⟩ := Nat.max_le.mp cut |>.imp_right Nat.max_le.mp
  have pp : n≤hostOrder n := by unfold hostOrder;omega
  have sm := path_rows_small (n:=n) U
  have sl : 2*U.slack n<n := (U.slots big).2.2.2.2.2
  have count := (U.row_sizes big).2.2.2.2.1
  have ns : 3≤n := by have := (U.slots big).1;omega
  obtain ⟨L⟩ := Deck.exists_deck s ns c0 stock sm (Nat.le_of_lt sl)
  obtain ⟨S,X,Z,plan,B,reg⟩ := Program.path_frame L.batch P e0 p s c0 wC l0 k0 capacity stock
    (Nat.succ_pos _) (Nat.le_trans frame pp)
  let N := hostOrder n
  let Q := 2*hubQuota w K N
  have dg : ∀ x,(rosterIncidence X.hub x).length≤Q := by rw [show Q=X.bound.fixedDegree from plan.degree.symm];exact X.bound.fixedRoom
  have guest := B.few_bad (fun x => dg (.inl x))
  have thin : B.badGuests.length≤2^((2*prepCoeff w K)*(N.log2.log2+1)^10) := by
    have m := Nat.le_trans guest (Nat.mul_le_mul plan.guard.rare
      (Nat.le_trans (Nat.le_succ _) plan.guard.degree))
    rw [←Nat.pow_add] at m
    unfold prepLevel mergeLogDepth at m
    rw [Nat.mul_assoc 2 (prepCoeff w K),Nat.two_mul (prepCoeff w K * (N.log2.log2+1)^10)]
    exact m
  have t := path_degree_sparse_fee _ _ Rat.natCast_nonneg (by decide : (0:Rat)<1)
    (Nat.le_trans key pp) thin
  rw [Rat.one_mul,←Rat.natCast_mul] at t
  have few : B.badGuests.length≤U.rows n :=
    (Nat.le_div_iff_mul_le U.positive.2.1).mpr (Rat.natCast_le_natCast.mp t)
  obtain ⟨A,keep,h1,h2,h3⟩ := L.after_exclusions B.badGuests few (U.middle n) (U.long n) (by omega)
  have h3' : A.third.length=U.short n := by omega
  obtain ⟨C,ok,counts⟩ := L.choose S wC c0 sm keep
  have edges : debit C=U.pathEdges n := by
    rw [(Deck.Quotas.counts L counts).1,Groups.paths,h1,h2,h3',keep.2.1];rfl
  have high : 2≤baseCut w K (hostOrder n) := by have := plan.sc.room;omega
  exact ⟨⟨L,S,X,Z,plan,B,reg,high,few,A,h1,h2,h3',keep,C,ok,counts,edges,big⟩⟩


namespace PathOpening
variable {U} {G ζ ε π : Rat} (A : PathOpening U P n w K l k G ζ ε π)
     (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)

noncomputable def volume : Volume A.C n :=
  A.deck.volume s stock (path_rows_small U) A.keep A.counts A.S A.high

theorem volume_debit :
    (A.volume s stock).unpinned+(A.X.hub.map HubPlacement.pins).sum=hostBudget n :=
  A.deck.volume_pin_stock s stock (path_rows_small U) A.keep A.counts A.S A.high A.X

theorem actual_stock :
    Volume.fraction (n:=n) (A.volume s stock).unpinned=
      (rosterLoadProfile A.X.hub n (Nat.succ_pos _)).stock :=
  (A.volume s stock).fraction_unpinned (Nat.succ_pos _) s.positive (A.volume_debit s stock)

theorem path_mass (T : EdgeLaw (hostOrder n)) (parents : ParentLaws A.C (hostOrder n)) :
    ((A.volume s stock).input T parents).pathMass=Volume.fraction (n:=n) (U.pathEdges n) := by
  change Volume.fraction (n:=n) (debit A.C)=_
  rw [A.edges]

theorem reserve_exact : debit A.C+A.deck.batch.ids.length=U.protectedEdges n := by
  rw [A.edges,A.deck.seats];rfl

end PathOpening
end BHPT.AtomPrep.Parity
