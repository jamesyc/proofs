module
public import BHPT.SmallCoreCopyChunkLedger
public import BHPT.SmallCoreDamagedSecond

@[expose] public section

/-! The nearly full first matching chunks meet the exact list
coloring interface at their actual size. No bound on the global
first graph is substituted for an individual chunk degree. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b p : Nat}

private theorem intCap (r : Rat) (r0 : 0≤r) :
    ((r.floor.toNat:Nat):Rat)≤r ∧ ∀ n : Nat,(n:Rat)≤r→n≤r.floor.toNat := by
  have floorNonneg : 0≤r.floor := Rat.le_floor_iff.mpr (by simpa using r0)
  have cast : (r.floor.toNat:Int)=r.floor := Int.toNat_of_nonneg floorNonneg
  refine ⟨?_,?_⟩
  · rw [←Rat.intCast_natCast,cast]
    exact Rat.floor_le _
  · intro n small
    apply Int.ofNat_le.mp
    rw [cast]
    exact Rat.le_floor_iff.mpr (by rwa [Rat.intCast_natCast])

theorem damaged_chunk_degree {floor d : Nat} {k : Rat}
    (b0 : 0<b) (k0 : 0<k)
    (big : 4/eps≤k) (nearFull : ((1-eps/4)*(b:Rat))≤(floor:Rat))
    (ratio : (p:Rat)=(b:Rat)*k)
    (degree : d*floor≤p+2*floor) : (d:Rat)≤(1+eps)*k := by
  have half0 : 0≤1+eps/2 := by decide +kernel
  have floor0 : 0<(floor:Rat) := by
    have lo : 0<1-eps/4 := by decide +kernel
    have a := Rat.mul_pos lo (Rat.natCast_pos.mpr b0)
    grind
  have more := Rat.mul_le_mul_of_nonneg_left nearFull half0
  have bRoom : (b:Rat)≤(1+eps/2)*(floor:Rat) := by
    have bn : 0≤(b:Rat) := Rat.natCast_nonneg
    dsimp [eps] at *
    grind
  have s := Rat.mul_le_mul_of_nonneg_right bRoom (Rat.le_of_lt k0)
  have h : (2:Rat)≤(eps/2)*k := by dsimp [eps] at *; grind
  have hh := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt floor0)
  have q := Rat.natCast_le_natCast.mpr degree
  push_cast at q
  rw [ratio] at q
  have all : (d:Rat)*(floor:Rat)≤((1+eps)*k)*(floor:Rat) := by
    dsimp [eps] at *
    grind
  exact Rat.le_of_mul_le_mul_right all floor0

theorem undamaged_chunk_degree {floor d : Nat} {k m : Rat}
    (b0 : 0<b) (k0 : 0≤k) (m0 : 0≤m) (m1 : m≤1)
    (big : 4≤m*(b:Rat)) (nearFull : ((1-m/2)*(b:Rat))≤(floor:Rat))
    (upper : k≤(1-m)*(b:Rat)) (ratio : (p:Rat)=(b:Rat)*k)
    (degree : d*floor≤p+2*floor) : d≤b := by
  have lo : 0<1-m/2 := by grind
  have floor0 : 0<(floor:Rat) := by
    have a := Rat.mul_pos lo (Rat.natCast_pos.mpr b0)
    grind
  have bPos : 0≤(b:Rat) := Rat.natCast_nonneg
  have prod := Rat.mul_nonneg m0 m0
  have pad := Rat.mul_le_mul_of_nonneg_left nearFull (Rat.le_of_lt lo)
  have kBound : k≤(1-m/2)*(floor:Rat) := by
    have s := Rat.mul_nonneg prod bPos
    grind
  have bk := Rat.mul_le_mul_of_nonneg_left kBound bPos
  have a : (2:Rat)≤m/2*(b:Rat) := by grind
  have ab := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt floor0)
  have q := Rat.natCast_le_natCast.mpr degree
  push_cast at q
  rw [ratio] at q
  have all : (d:Rat)*(floor:Rat)≤(b:Rat)*(floor:Rat) := by grind
  exact Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right all floor0)

theorem damaged_chunk_first (G : BipartiteCopies b b p) (L : Fin b→Fin b→Prop)
    (k : Rat) (floor s F : Nat) (b0 : 0<b)
    (k0 : 0<k) (thin : k≤(49:Rat)/100*(b:Rat))
    (big : 4/eps≤k) (nearFull : ((1-eps/4)*(b:Rat))≤(floor:Rat))
    (ratio : (p:Rat)=(b:Rat)*k) (size : p+b*s=mass (List.finRange b) (fun y => (palette L y).length))
    (room : s+F≤b) (sparse : (F:Rat)≤eps*k)
    (chunkLeft : ∀ x,G.leftDegree x*floor≤p+2*floor)
    (chunkRight : ∀ x,G.rightDegree x*floor≤p+2*floor)
    (tailCap : ∀ x,(forbiddenColors L x).length≤F)
    (headCap : ∀ y,(forbiddenSide L y).length≤F) :
    ∃ C : Paint G L,(∀ y,C.count y=firstTarget L s y) ∧
      ∀ y,(secondHeads L C y).length=s := by
  obtain ⟨floorLe,toFloor⟩ := intCap ((1+eps)*k)
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt k0))
  exact damaged_first L k k0 b0 ratio thin size room
    (fun x => toFloor _ (damaged_chunk_degree b0 k0 big nearFull ratio (chunkLeft x)))
    (fun y => toFloor _ (damaged_chunk_degree b0 k0 big nearFull ratio (chunkRight y)))
    floorLe sparse tailCap headCap

theorem undamaged_chunk_first (G : BipartiteCopies b b p) (k m : Rat) (floor s : Nat)
    (b0 : 0<b) (k0 : 0≤k) (m0 : 0≤m) (m1 : m≤1)
    (big : 4≤m*(b:Rat)) (nearFull : ((1-m/2)*(b:Rat))≤(floor:Rat))
    (upper : k≤(1-m)*(b:Rat)) (ratio : (p:Rat)=(b:Rat)*k)
    (room : s≤b) (size : p+b*s=b*b)
    (chunkLeft : ∀ x,G.leftDegree x*floor≤p+2*floor)
    (chunkRight : ∀ y,G.rightDegree y*floor≤p+2*floor) :
    ∃ C : Paint G (fun _ _ => True),(∀ y,C.count y=b-s) ∧
      ∀ y,(secondHeads (fun _ _ => True) C y).length=s := by
  let Always : Fin b→Fin b→Prop := fun _ _ => True
  have avail (y : Fin b) : (palette Always y).length=b := by
    have f : (forbiddenSide Always y).length=0 := by simp [forbiddenSide,Always]
    have h := palette_size Always y
    omega
  have total : b*(b-s)=p := by
    have mul :=  congrArg (fun n : Nat => b*n) (Nat.sub_add_cancel room)
    rw [Nat.mul_add] at mul
    omega
  obtain ⟨C,counts⟩ := G.undamaged_exact (b-s) total
    (fun x => undamaged_chunk_degree b0 k0 m0 m1 big nearFull upper ratio (chunkLeft x))
    (fun y => undamaged_chunk_degree b0 k0 m0 m1 big nearFull upper ratio (chunkRight y))
  refine ⟨C,counts,?_⟩
  exact second_heads_size Always s C
    (fun y => by simpa [firstTarget,avail] using counts y)
    (fun y => (avail y).symm ▸ room)

end BHPT.SmallCore.BipartiteCopies.Prescribed
