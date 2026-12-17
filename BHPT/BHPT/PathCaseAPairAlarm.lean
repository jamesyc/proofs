module
public import BHPT.PathCaseAPairReports
public import BHPT.PathCaseAOrigBank
public import BHPT.AtomBulkFinishTake

@[expose] public section

/-! Record the physical ordinary and spur-parent callbacks before
sampling the original chronology. The genuine recrop changes neither
the hidden raw index nor the predecessor veto of a registered pulse. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
open FamilyAnchorState NativeAnchorRun
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}

namespace BulkSeed

noncomputable def pathOrdinaryPair (S : BulkSeed R v c) (mark : Fin D.jobs.length→Nat→Bool)
    (i : Fin g) (y z : Fin v) : BulkPulse D i v :=
  S.load i z [y,z] (fun a t u=>if mark a t.val then 0 else S.corner y z a t u)

noncomputable def withSpurParents (pre : Tests R v) (mark : Fin D.jobs.length→Nat→Bool) : Tests R v :=
  fun y=>(fun a x=>(AtomTemplate.markedChildren (BulkSeed.emptyRow (R:=R) y a) (mark a) x:Rat))::pre y

theorem with_spur_parents_keep (pre : Tests R v) (mark : Fin D.jobs.length→Nat→Bool) (y : Fin v) :
    pre y⊆withSpurParents pre mark y :=
  fun _ m=>List.mem_cons_of_mem _ m

noncomputable def pairCards (S : BulkSeed R v c) (mark : Fin D.jobs.length→Nat→Bool)
    (U : AtomDecomposition F K) : List (BulkCard U v) :=
  (List.finRange g).flatMap fun i=>(List.finRange v).flatMap fun y=>(List.finRange v).map fun z=>
    ⟨i,(S.pathOrdinaryPair mark i y z).onOriginal U⟩

theorem native_pair_card (S : BulkSeed R v c) (mark : Fin D.jobs.length→Nat→Bool)
    (U : AtomDecomposition F K) (i : Fin g) (y z : Fin v) :
    (⟨i,(S.pathOrdinaryPair mark i y z).onOriginal U⟩ : BulkCard U v)∈S.pairCards mark U :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩⟩

theorem native_pair_card_count (S : BulkSeed R v c) (mark : Fin D.jobs.length→Nat→Bool)
    (U : AtomDecomposition F K) :
    (S.pairCards mark U).length=g*v^2 := by
  unfold pairCards
  simp only [List.length_flatMap,List.length_map,List.length_finRange,
    DegreeLedger.sum_map_const,Nat.pow_two,Nat.mul_comm]

end BulkSeed

namespace BulkBoard
variable (B : BulkBoard R v c) (M : B.Changes)

theorem path_spur_parents_registered (pre : BulkSeed.Tests R v)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a n,(M a).marked n=mark a n) (y : Fin v) :
    B.spurParents M∈BulkSeed.withSpurParents pre mark y := by
  have eq : B.spurParents M=(fun a (x : BulkSeed.Site (R:=R) y a)=>
      (AtomTemplate.markedChildren (BulkSeed.emptyRow (R:=R) y a) (mark a) x:Rat)) := by
    funext a x
    unfold spurParents
    rw [funext (same a)]
    rfl
  rw [eq]
  exact List.mem_cons_self

theorem ordinary_inner_static (mark : Fin D.jobs.length→Nat→Bool)
    (same : ∀ a n,(M a).marked n=mark a n) (i : Fin g) (y z : Fin v) :
    (B.ordinaryInner M i y z).pulse=B.seed.pathOrdinaryPair mark i y z := by
  have eq : (B.ordinaryInner M i y z).unmasked=fun a t u=>
      if mark a t.val then 0 else B.seed.corner y z a t u := by
    funext a x u
    have old := congrFun (congrFun (congrFun (B.edge_unmasked i y z) a) x) u
    change (if (M a).marked x.val then 0 else (B.inner i y z).weight a x)*
      ((B.inner i y z).item a x).increment [] (R.ExceptionalPrimary a) u=_
    rw [same a x]
    split
    · rw [Rat.zero_mul]
    · exact old
  unfold BulkReport.pulse BulkSeed.pathOrdinaryPair
  rw [eq]
  rfl

end BulkBoard
end BHPT.AtomPrep.PinMerge
