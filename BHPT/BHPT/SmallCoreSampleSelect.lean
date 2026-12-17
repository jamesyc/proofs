module
public import BHPT.SmallCoreSampleUnionNumeric

@[expose] public section

/-! Simultaneous balanced-cut expansion for a single actual sample
trace once its fixed weighted read plan satisfies the two elementary
forecast envelopes. -/
namespace BHPT.SmallCore.SampleFactorial
open SafePairs DiffuseOwner Coins ForestRun

def sampleLimit (A : Rat) (h : Nat) : Rat := (4:Rat)/5*A*(h:Rat)
def sampleCeiling (A : Rat) (b h : Nat) : Rat := A*(h:Rat)*sampleRate b h

theorem one_cut_probability (R : ForestRun b n) (L : List (SampleRead b))
    (A : Rat) (h : Nat) (h0 : 0<h) (_b0 : 0<b) (aLarge : 2560≤A)
    (can : boundedReads R L) (means : (forecast L).sum≤sampleCeiling A b h) :
    R.mean (fun tr => indicator (decide (sampleLimit A h≤(realized L tr).sum)))≤
      (sampleRatio b h)^sampleDegree h := by
  let s := (7:Rat)/10*A*(h:Rat)
  let k := sampleDegree h
  have a0 : 0<A := by grind
  have hPos := Rat.natCast_pos.mpr h0
  have s0 : 0<s := Rat.mul_pos (Rat.mul_pos (by decide +kernel) a0) hPos
  have kB : s+(k:Rat)≤sampleLimit A h := by
    unfold sampleLimit
    dsimp only [s,k,sampleDegree]
    push_cast
    have c := Rat.mul_le_mul_of_nonneg_right aLarge (Rat.le_of_lt hPos)
    grind
  have sample := sample_upper_tail R L can k s (sampleLimit A h) (Rat.le_of_lt s0) kB
  have bound : (forecast L).sum≤s*sampleRatio b h := by
    change _≤A*(h:Rat)*sampleRate b h at means
    rw [rate_to_ratio] at means
    dsimp only [s]
    grind
  have power := rat_pow_mono (sum_nonneg _ (forecast_nonneg L)) bound k
  rw [power_product] at power
  have t := Rat.le_trans sample power
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=k) s0)
  simpa only [Rat.mul_comm (s^k)] using t

def squareCuts (b h : Nat) : List (List (Fin b) × List (Fin b)) :=
  (selections (List.finRange b) h).flatMap fun I =>
    (selections (List.finRange b) h).map (Prod.mk I)

theorem square_cuts_length (b h : Nat) :
    (squareCuts b h).length=selectionCount b h*selectionCount b h := by
  simp only [squareCuts,List.length_flatMap,List.length_map,selections_size,List.length_finRange,
    DegreeLedger.sum_map_const]

theorem square_cut_members {b h : Nat} {I Y : List (Fin b)}
    (i : I.Sublist (List.finRange b)) (il : I.length=h)
    (y : Y.Sublist (List.finRange b)) (yl : Y.length=h) : (I,Y)∈squareCuts b h := by
  exact List.mem_flatMap.mpr ⟨I,il ▸ selections_cover i,
    List.mem_map.mpr ⟨Y,yl ▸ selections_cover y,rfl⟩⟩

def ranks (b : Nat) : List (Nat × List (Fin b) × List (Fin b)) :=
  (List.range (b/2)).flatMap fun j => (squareCuts b (j+1)).map fun p => (j+1,p)

theorem rowMass_flatMap (L : List α) (g : α→List β) (f : β→Rat) :
    rowMass (L.flatMap g) f=rowMass L (fun a => rowMass (g a) f) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold rowMass at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem finite_geometric (m : Nat) :
    rowMass (List.range m) (fun j => ((1:Rat)/8)^(j+1))≤(1:Rat)/4 := by
  let q : Rat := 1/8
  have q0 : 0≤q := by decide +kernel
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have reindex : rowMass (List.range (m+1)) (fun j => q^(j+1))=
        q+q*rowMass (List.range m) (fun j => q^(j+1)) := by
      rw [List.range_succ_eq_map]
      change q^(0+1)+rowMass ((List.range m).map Nat.succ) (fun j => q^(j+1))=_
      rw [rowMass_map]
      have eq : (fun j : Nat => q^(j.succ+1))=(fun j => q*q^(j+1)) := by
        funext j
        rw [show j.succ+1=(j+1)+1 by omega,Rat.pow_succ,Rat.mul_comm]
      rw [eq,rowMass_scale]
      simp
    change rowMass (List.range (m+1)) (fun j => q^(j+1))≤_
    rw [reindex]
    have p := Rat.mul_le_mul_of_nonneg_left ih q0
    change q*rowMass (List.range m) (fun j => q^(j+1)) ≤ q*((1:Rat)/4) at p
    exact Rat.le_trans (Rat.add_le_add_left.mpr p) (by decide +kernel)

theorem sample_good_trace (R : ForestRun b n) (b0 : 0<b)
    (A : Rat) (aLarge : 2560≤A)
    (reads : List (Fin b)→List (Fin b)→List (SampleRead b))
    (can : ∀ h>0, h≤b/2→∀ I Y, (I,Y)∈squareCuts b h→
      boundedReads R (reads I Y) ∧ (forecast (reads I Y)).sum≤sampleCeiling A b h) :
    ∃ tr,R.Reached tr ∧
      ∀ h>0,h≤b/2→∀ I Y,(I,Y)∈squareCuts b h→
        (realized (reads I Y) tr).sum<sampleLimit A h := by
  let bad (t : Nat × List (Fin b) × List (Fin b)) (tr : List (Fin b)) : Bool :=
    decide (sampleLimit A t.1≤(realized (reads t.2.1 t.2.2) tr).sum)
  let f (t : Nat × List (Fin b) × List (Fin b)) := R.mean (fun tr => indicator (bad t tr))
  have each (j : Nat) (jm : j∈List.range (b/2)) :
      rowMass (squareCuts b (j+1)) (fun p => f (j+1,p))≤((1:Rat)/8)^(j+1) := by
    have jb : j+1≤b/2 := Nat.succ_le_of_lt (List.mem_range.mp jm)
    have c (p : List (Fin b) × List (Fin b)) (pm : p∈squareCuts b (j+1)) :
        f (j+1,p)≤(sampleRatio b (j+1))^sampleDegree (j+1) := by
      have h := can (j+1) (by omega) jb p.1 p.2 pm
      exact one_cut_probability R _ A _ (by omega) b0 aLarge h.1 h.2
    have room := rowMass_le (squareCuts b (j+1)) _ _ c
    rw [rowMass_const,square_cuts_length] at room
    push_cast at room
    apply Rat.le_trans room
    rw [Rat.mul_comm]
    exact sample_union_budget b (j+1) b0
  have budget : rowMass (ranks b) f<(1:Rat) := by
    unfold ranks
    rw [rowMass_flatMap]
    simp only [rowMass_map]
    have top := rowMass_le (List.range (b/2)) _ _ each
    have m := Rat.le_trans top (finite_geometric (b/2))
    grind
  obtain ⟨tr,real,good⟩ := R.exists_no_bad (ranks b) bad budget
  refine ⟨tr,real,?_⟩
  intro h h0 hb I Y hy
  have j : h-1∈List.range (b/2) := List.mem_range.mpr (by omega)
  have hh : (h-1)+1=h := by omega
  have existsRank : (h,I,Y)∈ranks b := by
    apply List.mem_flatMap.mpr
    refine ⟨h-1,j,?_⟩
    change (h,I,Y)∈List.map (fun p => ((h-1)+1,p)) (squareCuts b ((h-1)+1))
    rw [hh]
    exact List.mem_map.mpr ⟨(I,Y),hy,rfl⟩
  have valid := good _ existsRank
  change decide (sampleLimit A h≤(realized (reads I Y) tr).sum)=false at valid
  exact Rat.not_le.mp (of_decide_eq_false valid)

end BHPT.SmallCore.SampleFactorial
