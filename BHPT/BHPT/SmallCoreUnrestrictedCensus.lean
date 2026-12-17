module
public import BHPT.SmallCoreGiantForestSubset
public import BHPT.SmallCoreOrdinaryInput

@[expose] public section

namespace BHPT.SmallCore.RawLedger
open Regular

variable {F : Family h} {n spare T₀ T : Nat} {ε : Rat}
  (U : RawLedger F n spare T₀ T ε)

abbrev giantNames := sortedMarks U.regular U.marked
abbrev genuineGiants := onNames (sort_family U.regular) U.giantNames
abbrev unrestricted := Family.append U.genuineGiants U.ordinary
abbrev giantTag (i : Fin U.giantNames.length) : Fin (U.giantNames.length+U.ordinaryCount) :=
  i.castAdd U.ordinaryCount
abbrev ordinaryTag (i : Fin U.ordinaryCount) : Fin (U.giantNames.length+U.ordinaryCount) :=
  i.natAdd U.giantNames.length

def giantTags := (List.finRange U.giantNames.length).map U.giantTag

theorem giantTags_nodup : U.giantTags.Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange _).imp (fun ne eq => ne (Fin.ext (congrArg (fun i : Fin (U.giantNames.length+U.ordinaryCount) => i.val) eq)))

theorem giantNames_nodup : U.giantNames.Nodup :=
  (List.nodup_finRange _).filter _

def allocatorOrigin (fallback : Fin U.count) (i : Fin (U.giantNames.length+U.ordinaryCount)) :
    Fin U.count :=
  Fin.addCases U.giantNames.get (fun _ => fallback) i

theorem allocatorOrigin_slot (fallback : Fin U.count) (i : Fin U.giantNames.length) :
    U.allocatorOrigin fallback (U.giantTag i)=U.giantNames.get i := by
  simp [allocatorOrigin]

theorem allocatorOrigin_inside (fallback : Fin U.count) (i : Fin _) (im : i∈U.giantTags) :
    U.allocatorOrigin fallback i∈U.giantNames := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
  rw [allocatorOrigin_slot]
  exact List.get_mem _ _

theorem allocatorOrigin_injective (fallback : Fin U.count)
    (i j : Fin _) (im : i∈U.giantTags) (jm : j∈U.giantTags)
    (eq : U.allocatorOrigin fallback i=U.allocatorOrigin fallback j) : i=j := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp im
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp jm
  rw [allocatorOrigin_slot,allocatorOrigin_slot] at eq
  exact congrArg U.giantTag (onNames_get_inj U.giantNames_nodup eq)

theorem ordinaryTag_not_giant (i : Fin U.ordinaryCount) : U.ordinaryTag i∉U.giantTags := by
  intro m
  obtain ⟨j,_,eq⟩ := List.mem_map.mp m
  have val := congrArg Fin.val eq
  change j.val=U.giantNames.length+i.val at val
  have lt := j.isLt
  omega

theorem unrestricted_giant (i : Fin U.giantNames.length) :
    U.unrestricted (U.giantTag i)=sort_family U.regular (U.giantNames.get i) := by
  simp [Family.append,onNames]

theorem unrestricted_ordinary (i : Fin U.ordinaryCount) :
    U.unrestricted (U.ordinaryTag i)=U.ordinary i := by
  simp [Family.append]

theorem unrestricted_giant_size (i : Fin _) (im : i∈U.giantTags) :
    (U.unrestricted i).size≤n := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
  rw [unrestricted_giant]
  exact U.ledger.bound _

theorem unrestricted_giant_pivot (i : Fin U.giantNames.length) :
    ∃ x,GiantPivot (U.unrestricted (U.giantTag i)) n spare x := by
  rw [unrestricted_giant]
  exact U.sorted_pivots _ (List.get_mem _ _)

noncomputable def unrestrictedRoot (i : Fin (U.giantNames.length+U.ordinaryCount)) :
    Fin (U.unrestricted i).order :=
  Fin.addCases (fun j => Classical.choose (U.unrestricted_giant_pivot j))
    (fun j => ⟨0,(U.unrestricted (U.ordinaryTag j)).nonempty⟩) i

noncomputable def unrestrictedPivot (i : Fin (U.giantNames.length+U.ordinaryCount)) :
    Option (Fin (U.unrestricted i).order) := by
  classical
  exact if i∈U.giantTags then some (U.unrestrictedRoot i) else none

theorem unrestricted_giant_root (i : Fin _) (im : i∈U.giantTags) :
    GiantPivot (U.unrestricted i) n spare (U.unrestrictedRoot i) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
  simpa only [unrestrictedRoot,Fin.addCases_left] using
    Classical.choose_spec (U.unrestricted_giant_pivot j)

theorem unrestricted_pivot_exact (i : Fin _) (im : i∈U.giantTags) :
    U.unrestrictedPivot i=some (U.unrestrictedRoot i) := by
  classical
  simp [unrestrictedPivot,im]

theorem unrestricted_no_ordinary_pivot (i : Fin U.ordinaryCount) :
    U.unrestrictedPivot (U.ordinaryTag i)=none := by
  classical
  simp [unrestrictedPivot,U.ordinaryTag_not_giant i]

theorem genuine_giant_mass :
    totalEdges U.genuineGiants=mass (Regular.marked U.marked) (Regular.sizes U.regular) := by
  rw [onNames_total]
  simpa only [List.map_map,Function.comp_def,sort_family,Regular.marked,Regular.sizes,sortedMarks,mass] using
    ((sort_flag_perm U.regular U.marked).map (Regular.sizes U.regular)).sum_nat

theorem unrestricted_giant_mass :
    mass U.giantTags (Regular.sizes U.unrestricted)=
      mass (Regular.marked U.marked) (Regular.sizes U.regular) := by
  rw [←U.genuine_giant_mass]
  unfold totalEdges Series mass giantTags
  rw [List.map_map]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]
  congr 2
  funext i
  exact congrArg Tree.size (U.unrestricted_giant i)

theorem unrestricted_mass :
    totalEdges U.unrestricted=mass (Regular.marked U.marked) (Regular.sizes U.regular)+totalEdges U.ordinary := by
  rw [Family.total_append,U.genuine_giant_mass]

theorem unrestricted_light :
    (totalEdges U.unrestricted : Rat)≤ε*(n:Rat)*(n:Rat) := by
  rw [U.unrestricted_mass]
  exact U.ledger.light

end BHPT.SmallCore.RawLedger
