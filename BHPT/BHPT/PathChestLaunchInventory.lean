module
public import BHPT.PathChestEForecast

@[expose] public section

/-! Freeze the immutable address partition and wall tests on the
original C remainder. They transfer to every subgraph payment and
every replacement of the seven-words without strengthening them to
universal constraints on payments. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I}
  {D : DBook I L S.remainder j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {Y : EBook I S.remainder t} {E : EBook I (D.afterGraph P) t}
  {J : FProgram (hostOrder b) g n} {V : LongRows J I}

structure LaunchInventory (S : Sweep I) (D : DBook I L S.remainder j q)
    (Y : EBook I S.remainder t) (V : LongRows J I) : Prop where
  names : (S.before ++ (((DPair.addresses j q).map fun z => pairedAddr D z.1 z.2) ++
    (List.finRange t).map Y.origin ++ (List.finRange n).map V.addr)).Perm (realAddresses C)
  shortLong : ∀ i z,D.guest i ≠ V.owner z
  shortSeven : ∀ i z,D.guest i ≠ (Y.origin z).1
  longSeven : ∀ i z,V.owner i ≠ (Y.origin z).1
  wallD : ∀ i x,S.occupied (D.guest i) x → D.before i x=false
  wallE : ∀ i x,S.occupied i x → Y.free i x=false
  wallF : ∀ i x,S.occupied (V.owner i) x → J.free i x=false
  sl : ∀ i,Y.side (L.left.toFun i)=false
  sr : ∀ i,Y.side (L.right.toFun i)=true
  ends : ∀ i,(J.ends i).1≠L.special ∧ (J.ends i).2≠L.special
  wall : ∀ a,J.free a L.special=false
  quota : ∀ a,(jobsOf J a).length≤g
  lower : ∀ a,g≤2*(jobsOf J a).length

theorem LaunchInventory.transfer (h : LaunchInventory S D Y V)
    (origin : E.origin=Y.origin) (side : E.side=Y.side) (free : E.free=Y.free) :
    S.distributed D E V ∧ Segregated S D E V ∧ TaskRegister D E J := by
  refine ⟨?_,⟨h.shortLong,?_,?_,h.wallD,?_,h.wallF⟩,⟨?_,?_,h.ends,h.wall,h.quota,h.lower⟩⟩
  · rw [Sweep.distributed,nextJobs,origin]
    exact h.names
  · rw [origin];exact h.shortSeven
  · rw [origin];exact h.longSeven
  · rw [free];exact h.wallE
  · rw [side];exact h.sl
  · rw [side];exact h.sr

theorem LaunchInventory.stock (h : LaunchInventory S D Y V)
    (P : PaidOrdinaryAtoms D.roster.templates) (start : BudgetB I) :
    (D.afterGraph P).edges.length = 7*t+3*(j*q)+11*n ∧
    (targetDiag D (peelBook Y (D.paidEdges P)) J false +
      targetDiag D (peelBook Y (D.paidEdges P)) J true)%2 =
      ((peelBook Y (D.paidEdges P)).debit false+(peelBook Y (D.paidEdges P)).debit true)%2 := by
  have names := (h.transfer (P:=P) (E:=peelBook Y (D.paidEdges P)) rfl rfl rfl).1
  have before := S.stock names start
  have total := size_after_D (D:=D) (P:=P) (n:=n) (t:=t) (by omega)
  exact ⟨total,target_parity (S.parity names start) total h.sl h.sr⟩

end BHPT.PathCase.StageG
