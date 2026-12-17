module
public import BHPT.PathCaseAPreRawRoster
public import BHPT.PathCaseAMixedRowsReady

@[expose] public section

namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g c : Nat}

def pathRawMenu (J J₂ : List (Fin g)) (nJ : J.Nodup) (nJ₂ : J₂.Nodup) : List (RawQuery v g) :=
  preBInventory J J₂ nJ nJ₂ ++ (List.finRange v).map (fun y=>RawQuery.neighbors (RawStar.degree y))

theorem path_raw_degree_mem (J J₂ : List (Fin g)) (nJ : J.Nodup) (nJ₂ : J₂.Nodup) (y : Fin v) :
    RawQuery.neighbors (RawStar.degree y)∈pathRawMenu J J₂ nJ nJ₂ :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))

theorem path_raw_B_mem (J J₂ : List (Fin g)) (nJ : J.Nodup) (nJ₂ : J₂.Nodup) :
    preBInventory (v:=v) J J₂ nJ nJ₂⊆pathRawMenu J J₂ nJ nJ₂ :=
  fun _ h=>List.mem_append_left _ h

theorem path_raw_rank (J J₂ : List (Fin g)) (nJ : J.Nodup) (nJ₂ : J₂.Nodup)
    (t : RawQuery v g) (m : t∈pathRawMenu J J₂ nJ nJ₂) : t.rank≤3 := by
  rcases List.mem_append.mp m with h|h
  · exact preB_rank J J₂ nJ nJ₂ t h
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    change (1:Nat)≤3
    decide

theorem path_raw_sample_size (J J₂ : List (Fin g)) (nJ : J.Nodup) (nJ₂ : J₂.Nodup)
    (big : 16≤v) (few : g≤2*v) (K : Nat) (exp : 33≤K) :
    (pathRawMenu (v:=v) J J₂ nJ nJ₂).length+v≤(sampleScale v)^K := by
  have old := preB_sample_size (v:=v) J J₂ nJ nJ₂ big few
  have sq : 2≤sampleScale v := by
    have z := (Nat.le_log2 (by omega : v≠0)).mpr (show 2^4≤v from big)
    change 2≤2^(v.log2/4)
    exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤v.log2/4 by omega)
  have v0 : 0<v := by omega
  have host : v≤(sampleScale v)^32 := sample_scale_test_count v v 4 big (by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right v0 (show 1≤4 by decide))
  have c : 2*(sampleScale v)^32≤(sampleScale v)^33 := by
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ sq
  simp only [pathRawMenu,List.length_append,List.length_map,List.length_finRange]
  exact Nat.le_trans (by omega) (Nat.le_trans c (Nat.pow_le_pow_right (by omega) exp))

end BHPT.PathCase.RawThin

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Decomp PathCase PathCase.RawThin PinMerge
variable {g K w l v n c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold (hostOrder n))

/-- Install raw physical adjacency and both old B panel families on the
same P3 tape, measured by the actual fixed-skeleton parent occurrence cap. -/
theorem path_early_raw_hook (J J₂ : List (Fin g)) (nJ : J.Nodup) (nJ₂ : J₂.Nodup)
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (K₀ : Nat) (exp : 33≤K₀) (few : g≤2*(hostOrder n))
    (P : BulkPaint (hostOrder n) g c) (marks : List (P3Read (hostOrder n) g c))
    (δ q ρ : Rat) (p : Fin g→Rat) (δ0 : 0<δ) (q01 : 0≤q∧q≤1)
    (ρ0 : 0<ρ) (ρ1 : ρ≤1) (ps : ∀ i,0≤p i ∧ p i≤ρ)
    (track : marks.length≤(sampleScale (hostOrder n))^K₀)
    (markerBudgets : ∀ z∈marks,VerifiedReadBudget (coordinates (hostOrder n) g) (z.early P) (sampleScale (hostOrder n)))
    (size : 2*(X.columnCap+1)≤(sampleScale (hostOrder n))^2)
    (big : hookCutoff (K₀+1) 3 4 δ≤hostOrder n) :
    OuterKeepHook (hostOrder n) g K₀ (sampleScale (hostOrder n)) (keepLaw q ρ) δ
      (P3Outer (S.rawSkeletonRoster X allow) excluded (pathRawMenu J J₂ nJ nJ₂) P marks δ q ρ p) := by
  have v16 := Nat.le_trans (Nat.le_max_left ..) big
  have pop : (S.rawSkeletonRoster X allow).count≤4*(hostOrder n) := by
    exact Nat.le_trans (S.raw_skeleton_count X allow) (by omega)
  exact p3_outer_hook (S.rawSkeletonRoster X allow) excluded K₀ 3 4 (2*(X.columnCap+1))
    (by decide) (by decide) (by omega) δ q ρ p δ0 q01 ρ0 ρ1 ps
    (pathRawMenu J J₂ nJ nJ₂) (path_raw_sample_size J J₂ nJ nJ₂ v16 few K₀ exp)
    (path_raw_rank J J₂ nJ nJ₂) pop (by omega)
    (fun x=>Nat.le_trans (S.raw_skeleton_parent X allow x) (by omega))
    (fun i=>Nat.le_trans (S.raw_skeleton_guest X allow i) (by omega))
    size big P marks track markerBudgets

end BHPT.AtomPrep.Parity.Program
