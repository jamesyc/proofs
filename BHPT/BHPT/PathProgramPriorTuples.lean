module
public import BHPT.PathProgramPriorColumns
public import BHPT.PathCaseACanonicalCatalogueKeys
public import BHPT.PathCaseAPreTupleTwoRadii

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition
open Decomp Nibble
variable {g v K w : Nat} {F : Family g} {D : AtomDecomposition F K} {L : Fin g→Nat}

theorem path_costed_jobs_order (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v)
    (hosts : g≤2*v) (v2 : 2≤v) : D.jobs.length≤v^3 := by
  let first (a : Fin D.jobs.length) : D.Cell := ⟨a,⟨0,(D.job a).2.positive⟩⟩
  let V : List (Site F) := (List.finRange g).flatMap fun i =>
    (List.finRange (F i).order).map (Sigma.mk i)
  have pair : ∀ (p q : (j : Fin g) × OriginalAtom (F j) K)
      (u : Fin p.2.free.length) (w : Fin q.2.free.length),
      p.2∈(D p.1).atoms → q.2∈(D q.1).atoms →
      (⟨p.1,p.2.free.get u⟩ : (i : Fin g) × Fin (F i).order) =
        ⟨q.1,q.2.free.get w⟩ → p=q := by
    rintro ⟨i,A⟩ ⟨j,B⟩ u w m n eq
    have ij : i=j := congrArg Sigma.fst eq
    subst j
    have ab : A.free.get u=B.free.get w := eq_of_heq (Sigma.mk.inj eq).2
    have same := cost.unique i A m B n _ (A.free.get_mem u) (ab.symm ▸ B.free.get_mem w)
    exact congrArg _ same
  have inj {a b : Fin D.jobs.length} (e : D.cell (first a)=D.cell (first b)) : a=b :=
    Decomp.get_inj cost.jobs (pair (D.job a) (D.job b) (first a).2 (first b).2
      (D.job_mem a) (D.job_mem b) e)
  have ds : ((List.finRange D.jobs.length).map fun a => D.cell (first a)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e => ne (inj e)))
  have sub : ((List.finRange D.jobs.length).map fun a => D.cell (first a))⊆V := by
    intro x m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩
  have sz := ds.length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at sz
  have b : V.length≤g*v := by
    unfold V
    apply Nat.le_trans (flatMap_length_bound _ _ v (fun i _ => by
      rw [List.length_map,List.length_finRange]; exact within i))
    simp only [List.length_finRange,Nat.le_refl]
  have exp : 2*v*v≤v^3 := by
    have p := Nat.mul_le_mul_right (v*v) v2
    rw [show v^3=v*v*v by simp [Nat.pow_succ]]
    simpa only [←Nat.mul_assoc] using p
  exact Nat.le_trans sz (Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right v hosts) exp))

end BHPT.AtomPrep.AtomDecomposition

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "K₀" => (max D₀ (prepMask w K N))
local notation "r" => A.X.bound.radius
local notation "small" => (prepRadius A.Z)
local notation "α" => (pathAmp c)
local notation "ρ" => G.jointFloor
local notation "seat" => (A.working c0 cut s stock fine)
local notation "clean" => (A.S.expand_clean A.C A.high A.ok)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Supply" => (fun L : SparsePalette N g=>T.ink_supply A.Z.steps B.scale (L.ground A.X.hub r))

noncomputable def priorWriters : List (BulkWriter N (seat).p) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  let q : 0<primaryMin c/2 := Rat.mul_pos d.1 (Rat.inv_pos.mpr (by decide))
  (A.tiltBook c0 cut s stock fine).workingWriters q
    (by have := d.2.1; simp only [Rat.div_def]; grind only)
    (by have := d.2.2; grind only) (Rat.mul_pos q (Rat.inv_pos.mpr (by decide)))
    (A.fill c0 cut) (A.shallow c0 cut s stock fine)

theorem prior_writers_count : (A.priorWriters s c0 stock cut fine).length=N+1 := by
  unfold priorWriters
  exact PathJointBook.working_writers_size ..

noncomputable def priorLines :=
  A.S.canonical_path_lines A.C A.high A.ok clean (Nat.succ_pos _) A.X.scaffoldPalette
    (seat).law (seat).trials G.joint_floor.1 Supply
    (fun x=>Nat.le_trans (A.incidence x) (Nat.le_max_left ..))
    (fun x=>Nat.le_trans (A.frame.thin x) (Nat.le_max_right ..))

variable (prices : PathPrices U n a ζ G)
local notation "Lines" => (A.priorLines s c0 stock cut fine B T)

include c0 prices in
theorem prior_joint_small : ρ≤1 := by
  have w := G.joint_floor.2.1
  have d := (primary_floor_ranges c0).2.2.2.2.2.1
  rw [prices.delta] at w
  simp only [Rat.div_def] at w
  grind only

noncomputable def priorCatalogue :=
  pathCatalogue Lines (amp c).1 (A.rate c0 cut s stock fine) A.incidence G.joint_floor.1
    (prior_joint_small c0 prices)

local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Snapshot" => (A.priorSnapshot B T c0)

noncomputable def priorTuples : List (AtomTupleForecast N g 5) :=
  (Cat).pathTupleMenuAt (Snapshot).rate Writers (amp c).1 small

local notation "Tuples" => (A.priorTuples s c0 stock cut fine B T prices)

include s in 
theorem prior_catalogue_card (l0 : 1≤l) (v2 : 2≤N) : (Cat).jobs.length≤N^11 := by
  have jobs := path_costed_jobs_order (A.S.costed A.C A.high A.ok l0)
    (A.deck.batch.orders s) s.upper v2
  have lines := A.S.canonical_path_lines_count A.C A.high A.ok clean (Nat.succ_pos _)
    A.X.scaffoldPalette (seat).law (seat).trials G.joint_floor.1 Supply
    (fun x=>Nat.le_trans (A.incidence x) (Nat.le_max_left .. : D₀≤K₀))
    (fun x=>Nat.le_trans (A.frame.thin x) (Nat.le_max_right .. : prepMask w K N≤K₀))
    3 v2 jobs
  change ((Lines).flatMap PathCatalogueLine.entries).length≤_
  have bound := flatMap_length_bound (Lines) PathCatalogueLine.entries 4
    (fun a _=>by simp [PathCatalogueLine.entries])
  rw [show 11=9+2 by decide,Nat.pow_add]
  exact Nat.le_trans bound (Nat.mul_le_mul lines (Nat.pow_le_pow_left v2 2))

theorem prior_tuple_count (l0 : 1≤l) (v5 : 5≤N) (rank : K+1≤N) :
    (Tuples).length≤N^(3*K+15) := by
  have v2 : 2≤N := by omega
  have h : (Writers).length≤N^2 := by
    rw [A.prior_writers_count s c0 stock cut fine,Nat.pow_two]
    have t := Nat.mul_le_mul_left N v2
    omega
  have q := (Cat).path_tuple_split_count (Snapshot).rate Writers (amp c).1 small 11 2 v2 s.upper v5 rank
    (A.prior_catalogue_card s c0 stock cut fine B T prices l0 v2) h
  exact Nat.le_trans q (Nat.pow_le_pow_right (by omega) (by omega))

end BHPT.AtomPrep.Parity.PathOpening
