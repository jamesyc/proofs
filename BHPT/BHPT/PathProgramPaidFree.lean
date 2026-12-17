module
public import BHPT.PathProgramMaster
public import BHPT.PathProgramQuota
public import BHPT.PathProgramPrepaint

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "Raw" => (fullRawMenu (v:=N) A.rows.first A.rows.second A.rows.third A.firstUnique
  A.secondUnique A.thirdUnique A.rows.rows A.rows.distinct)
local notation "Sk" => (pathSkeleton w K N)
local notation "V" => ((hostOrder n):Rat)


theorem skeleton_origin {i : Fin g} {x : Fin N} (r : rosterHome A.X.hub i x) :
    ∃ t,t∈(A.S.D i).skeleton ∧ A.X.label i t=x := by
  obtain ⟨h,m,rfl,rfl⟩ := r
  obtain ⟨l,e⟩ := A.X.host_hub_surj ⟨h,m⟩
  rw [←show (A.X.hostHub l).val.guest = h.guest from congrArg (fun u=>u.val.guest) e,
     ←show (A.X.hostHub l).val.site = h.site from congrArg (fun u=>u.val.site) e,
     A.X.hostHub_guest,A.X.hostHub_image]
  exact ⟨l.val.2,(A.X.valid _).hubsInside (A.S.D.heavy_first_mem.mp l.property),rfl⟩

variable (I : A.S.D.Installed (hostOrder n)) 
    (B : BulkBoard A.R (hostOrder n) 5) (M : B.Changes)
    {keep : NativePort (hostOrder n) g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
    (scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
      (A.R.table I.label I.slotOK I.edgeOK)) (Q : B.Built M keep tests η)
local notation "G" => (A.S.exterior_from_scoped A.C A.high A.ok I B M scope Q)
local notation "Y" => (A.R.pay (scope.paid Q.paid Q.purchased))


theorem paid_free_away (Z : A.deck.batch.Ports G)
    (fixed : ∀ i x, x∈(A.S.D i).skeleton→I.label i x=A.X.label i x)
    {PC f : Nat} {pnd : List (Fin N × Fin N)}
    (R : LeafRoster.BReceipt (L:=A.deck.batch.roster G Z) (H:=(G).residual) pnd PC f)
    (i : Fin g) (x : Fin N) (ok : R.free i x=true) : ¬rosterHome A.X.hub i x := by
  intro home
  obtain ⟨t,sk,h⟩ := A.skeleton_origin home
  have ac : t∈(A.S.D i).anchors := List.mem_append_left _ (List.mem_append_left _ sk)
  let D := A.S.trim A.C A.high A.ok
  exact Z.unused i x ((R.free_iff i x).mp ok).1 t
    (fun o=>(D.cuts i).safe t o ac)
    ((D.at_anchor I Y ac).trans ((fixed i t sk).trans h))
end BHPT.AtomPrep.Parity.PathOpening
