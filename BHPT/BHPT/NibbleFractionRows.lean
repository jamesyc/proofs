module
public import BHPT.NibbleFractionalDrift
public import BHPT.NibbleWatchFactory

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def fractionRows (G : Hypergraph v m) (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) :
    List (TrackedRow v m) :=
  let _ := G
  (List.finRange v).map (fun x => (x,a)) ++
    L.flatMap (fun j => (T j).flatMap (fun t => t.map (fun f => (f.site,factorWeight a f))))

theorem fractionRows_weight (G : Hypergraph v m) (a : Fin m→Rat) (L : List ι)
    (T : ι→ProductTest v m) (x : Fin v) : (x,a)∈fractionRows G a L T :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)

theorem fractionRows_factor (G : Hypergraph v m) (a : Fin m→Rat) (L : List ι)
    (T : ι→ProductTest v m) (j : ι) (hj : j∈L) (t : List (Factor v m)) (ht : t∈T j)
    (f : Factor v m) (hf : f∈t) : (f.site,factorWeight a f)∈fractionRows G a L T :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr ⟨t,ht,
    List.mem_map.mpr ⟨f,hf,rfl⟩⟩⟩)

theorem fractionRows_dominated (G : Hypergraph v m) (a : Fin m→Rat) (L : List ι)
    (T : ι→ProductTest v m) (C : Rat) (C1 : 1≤C) (a0 : ∀ e,0≤a e)
    (box : ∀ j∈L,∀ t∈T j,∀ f∈t,f.Boxed C) :
    ∀ r∈fractionRows G a L T,∀ e,(r.2 e).abs≤2*C*a e := by
  intro r hr e
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [Rat.abs_of_nonneg (a0 e)]
    have q := Rat.mul_le_mul_of_nonneg_right (show 1≤2*C by grind) (a0 e)
    simpa only [Rat.one_mul] using q
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact factorWeight_bound a f C a0 (box j hj t ht f hf) e

def emptyStockWatch (G : Hypergraph v m) (B : Nat) (R : Rat) (q : TailScale) :
    StockWatch G B R := ⟨[],0,Rat.le_refl,q,fun _ => Rat.le_refl,by
      simp only [Rat.mul_zero]; grind,by simp only [Rat.mul_zero,Rat.zero_mul]; grind⟩

def emptyMixedWatch (v m B : Nat) (R : Rat) (q : TailScale) : MixedWatch v m B R where
  terms := []
  sites := []
  site_nd := by simp
  covers := by simp
  bound := 1
  bound1 := Rat.le_refl
  degree := 0
  local_rank := by simp
  local_degree := by intro; exact Nat.le_refl _
  boxes := by simp
  q₀ := q
  q₁ := q
  jump₀ := by simp only [mixedWidth,Rat.natCast_ofNat,Rat.mul_zero]; grind
  jump₁ := by simp only [mixedWidth,Rat.natCast_ofNat,Rat.mul_zero]; grind
  variance₀ := by simp only [mixedWidth,Rat.natCast_ofNat,Rat.mul_zero,Rat.zero_mul]; grind
  variance₁ := by simp only [mixedWidth,Rat.natCast_ofNat,Rat.mul_zero,Rat.zero_mul]; grind

theorem driftAllowance_nonneg (B : Nat) (C E Q : Rat) (C0 : 0≤C) (E0 : 0≤E) (Q0 : 0≤Q) :
    0≤driftAllowance B C E Q := by
  have c0 : 0≤C^B := Rat.pow_nonneg C0
  have b0 : 0≤(B:Rat) := Rat.natCast_nonneg
  have bp : 0≤(B:Rat)+1 := Rat.add_nonneg b0 (by decide)
  unfold driftAllowance
  exact Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg b0 c0) E0)
     (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
       (Rat.mul_nonneg (by decide) bp) c0) b0) b0) Q0)

end BHPT.Nibble
