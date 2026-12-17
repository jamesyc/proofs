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

def surplus (a : Rat) (n : Nat) := natCeil (2*a*(hostOrder n:Rat))

theorem empty_query (i : Fin g) :
    RawQuery.neighbors (RawStar.room i [] List.nodup_nil)∈Raw := by
  apply List.mem_append_right
  apply intro_row_mem _ _ _ _ _ _ [] List.nodup_nil (Nat.zero_le _)
  simp only [introRow,List.mem_cons,List.mem_map]
  exact .inr (.inr (.inr (.inr ⟨i,List.mem_finRange _,rfl⟩)))

theorem trim_counts (s : NormalStock n F) (a0 : 0<a)
    (close : δ≤a/2) (old : ((Sk:Nat):Rat)≤(a/2)*V) :
    (∀ i,((A.quota i+Sk:Nat):Rat)≤(A.quotaRate a i-δ)*V) ∧
    (∀ i,(A.quotaRate a i+δ)*V≤((A.quota i+surplus a n:Nat):Rat)) ∧
    g*surplus a n<(U.slack n+1)*(4*U.u*surplus a n) := by
  have p : 0<N := by unfold hostOrder;omega
  have vp := Rat.natCast_pos.mpr p
  have aN := Rat.mul_pos (Rat.mul_pos (by decide +kernel : (0:Rat)<2) a0) vp
  have top := (natCeil_between _ (Rat.le_of_lt aN)).1
  have hi := Rat.mul_le_mul_of_nonneg_right close (Rat.le_of_lt vp)
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [quotaRate,Rat.natCast_add]
    have eq := Rat.div_mul_cancel (a:=(A.quota i:Rat)) (Rat.ne_of_gt vp)
    grind only
  · intro i
    rw [quotaRate,Rat.natCast_add]
    have eq := Rat.div_mul_cancel (a:=(A.quota i:Rat)) (Rat.ne_of_gt vp)
    unfold surplus
    grind only
  · rw [←Nat.mul_assoc, Nat.mul_comm (U.slack n+1), Nat.mul_add,Nat.mul_one]
    have l := (U.stocks A.big).slack
    rw [Nat.mul_assoc] at l ⊢
    have j := s.upper
    have u := U.positive.1
    exact Nat.mul_lt_mul_of_pos_right (by omega) (natCeil_positive _ aN)

noncomputable def noSpine (u x : Fin (hostOrder n)) : Bool :=
  decide (u∈oldNeighbors A.X.skeletonEdges x)

private theorem incidence_length {v : Nat} (L : List (Edge v)) (x : Fin v) :
    edgeIncidence x L=(oldNeighbors L x).length := by
  unfold edgeIncidence
  induction L with
  | nil => rfl
  | cons y L ih =>
    unfold oldNeighbors at ih ⊢
    by_cases h : x=y.low
    · simpa [List.filter_cons,Graph.incident,h] using ih
    · by_cases k : x=y.high
      · simpa [List.filter_cons,Graph.incident,h,k,y.low_ne_high.symm] using ih
      · simpa [List.filter_cons,Graph.incident,h,k] using ih

structure TrimBooks (a : Rat) (ω : RawAddress (hostOrder n) g→Bool)
    (E : Exterior A.C n) (Z : A.deck.batch.Ports E) : Prop where
  parents : A.deck.batch.roster E Z=A.S.rawSkeletonRoster A.X Z.ok
  quota : ∀ i,(List.finRange N).countP (Z.ok i)=A.quota i
  row : ∀ i,edits (List.finRange N) (rawAllowed ω i) (Z.ok i)≤Sk+surplus a n
  column : ∀ x,edits (List.finRange g) (fun i=>rawAllowed ω i x)
    (fun i=>Z.ok i x)≤A.X.columnCap+4*U.u*surplus a n
  shield : Remove (rawGraph ω) E.residual⊆A.X.skeletonEdges
  damage : ∀ x,edgeIncidence x (Remove (rawGraph ω) E.residual)≤A.X.columnCap*Sk

variable (I : A.S.D.Installed (hostOrder n)) 
    (B : BulkBoard A.R (hostOrder n) 5) (M : B.Changes)
    {keep : NativePort (hostOrder n) g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
    (scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
      (A.R.table I.label I.slotOK I.edgeOK)) (Q : B.Built M keep tests η)
local notation "G" => (A.S.exterior_from_scoped A.C A.high A.ok I B M scope Q)
local notation "Y" => (A.R.pay (scope.paid Q.paid Q.purchased))

set_option maxHeartbeats 1100000 in
theorem trim_opening (s : NormalStock n F) (a0 : 0<a)
    (close : δ≤a/2) (old : ((Sk:Nat):Rat)≤(a/2)*V)
    (own : A.X.Prepaint I keep)
    (fixed : ∀ i x, x∈(A.S.D i).skeleton→I.label i x=A.X.label i x)
    {allow : Fin g→Fin N→Bool}
    {Paint : BulkPaint N g 5} {X : List (P3Read N g 5)} {p ρ : Rat}
    (H : P3Outer (A.S.rawSkeletonRoster A.X allow) A.noSpine Raw Paint X δ p ρ (A.quotaRate a) keep) :
    ∃ Z : A.deck.batch.Ports G, A.TrimBooks a (raw H.tape) G Z := by
  obtain ⟨lo,hi,money⟩ := A.trim_counts s a0 close old
  obtain ⟨Z,size,row,col,loss⟩ := A.S.protected_scoped_masks A.C A.high A.ok I B M scope Q H A.X own
    (by unfold hostOrder;omega) A.empty_query A.quota (U.slack n) (surplus a n) (4*U.u*surplus a n)
    Sk (fun i => by rw [Scaffold.occupied,List.length_map];exact A.path_skeleton i)
    (fun i=>(A.quota_bounds i).1) lo hi money
  refine ⟨Z,A.S.scoped_roster A.C A.high A.ok I B M scope Q A.X fixed Z,size,row,col,?_,?_⟩
  · intro e em
    have r : raw H.tape (.inl e)=true := (List.mem_filter.mp (SmallCore.Hall.mem_without.mp em).1).2
    rw [RawThin.physical_real,H.selected] at r
    apply own.old e _ (by simpa using r)
    apply (A.S.trim A.C A.high A.ok).lost_raw_edges I Y H.tape _ em
    intro f mf
    rw [H.selected]
    apply Q.edges
    rw [←scope.paid_edges Q.paid Q.purchased]
    exact (A.R.rows_edges _).mem_iff.mp mf
  · intro x
    refine Nat.le_trans (loss x) ?_
    rw [incidence_length]
    exact A.X.physical_skeleton_degree _ A.path_skeleton x

end BHPT.AtomPrep.Parity.PathOpening
