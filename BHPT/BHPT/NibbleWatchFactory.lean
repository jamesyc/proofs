module
public import BHPT.NibbleWholeRound

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def SizeReady (N K : Nat) (z A : Rat) : Prop :=
  16≤N.log2 ∧
  4*A*(((K+3:Nat):Rat)/z)≤(N.log2:Rat) ∧
  16*A*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z)≤(N.log2:Rat)

theorem eventually_size_ready (K : Nat) (z A : Rat) :
    ∃ N₀ : Nat,∀ N≥N₀,SizeReady N K z A := by
  obtain ⟨N₀,h⟩ := eventually_bin
    (max (4*A*(((K+3:Nat):Rat)/z)) (16*A*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z)))
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨x,y⟩ := h N hN
  rw [Rat.max_def] at y
  refine ⟨x,?_,?_⟩ <;> split at y <;> grind

def makeRowWatch (G : Hypergraph v m) (B N K : Nat) (R z A M : Rat)
    (z0 : 0<z) (A0 : 0≤A) (M0 : 0≤M)
    (size : SizeReady N K z A) (T : List (SurvivalTerm v)) (sites : ∀ x,siteLoad T x≤M)
    (jump : (B:Rat)*M≤A/(N.log2:Rat)^3)
    (variance : (B:Rat)*R*M*((List.finRange v).map (siteLoad T)).sum≤A/(N.log2:Rat)^3) :
    StockWatch G B R :=
  let cap := dyadic_inverse_cubic_budget N K z A ((B:Rat)*M)
    ((B:Rat)*R*M*((List.finRange v).map (siteLoad T)).sum) z0 A0 size.1 size.2 jump variance
  ⟨T,M,M0,dyadicScale N K z z0,sites,cap.1,cap.2⟩

def makeSupportWatch (G : Hypergraph v m) (B N K : Nat) (R z A : Rat)
    (z0 : 0<z) (A1 : 1≤A) (size : SizeReady N K z A)
    (U : List (Fin v)) (nd : U.Nodup) (cap : (B:Rat)≤A)
    (load : (B:Rat)*R*(U.length:Rat)≤A*(N:Rat)) : StockWatch G B R := by
  have n0 : 0<N := by have q := Nat.log2_le_self N; have h := size.1; omega
  let q := dyadicScale N K (z*(N:Rat)) (Rat.mul_pos z0 (Rat.natCast_pos.mpr n0))
  refine ⟨activeTerms U,1,by decide,q,?_,?_,?_⟩
  · intro x
    rw [siteLoad_active U nd x]
    cases decide (x∈U) <;> decide
  · have u := dyadic_linear_budget N K z A (B:Rat) 0 z0 (by grind) size.1 size.2 cap
      (by simpa only [Rat.mul_zero] using Rat.mul_nonneg (by grind : 0≤A) (Rat.natCast_nonneg : 0≤(N:Rat)))
    change q.scale*(B:Rat)≤1/2 ∧ _ at u
    simpa only [Rat.mul_one] using u.1
  · rw [total_active_siteLoad U nd,Rat.mul_one]
    have v := dyadic_linear_budget N K z A 1 ((B:Rat)*R*(U.length:Rat)) z0 (by grind)
      size.1 size.2 A1 (by simpa only [Rat.one_mul] using load)
    change _ ∧ 2*(q.scale*1)*(q.scale*1)*((B:Rat)*R*(U.length:Rat))≤1/2 at v
    simpa only [Rat.mul_one] using v.2

def makeMixedWatch (B D N K : Nat) (R C z A : Rat) (z0 : 0<z) (A0 : 0≤A) (C1 : 1≤C)
    (size : SizeReady N K z A) (T : ProductTest v m) (U : List (Fin v))
    (nd : U.Nodup) (shape : ∀ t∈T,t.length≤B) (support : ∀ t∈T,∀ f∈t,f.site∈U)
    (counts : ∀ x,count T (fun t => hasSite t x)≤D)
    (box : ∀ t∈T,∀ f∈t,f.Boxed C)
    (jump : mixedWidth B D C≤A)
    (cap1 : mixedWidth B D C*mixedWidth B D C*((U.length:Rat)*(R+1))≤A*(N:Rat))
    (cap2 : mixedWidth B D C*mixedWidth B D C*((U.length:Rat)*(B:Rat)*R)≤A*(N:Rat)) :
    MixedWatch v m B R := by
  have n0 : 0<N := by have q := Nat.log2_le_self N; have h := size.1; omega
  let q := dyadicScale N K (z*(N:Rat)) (Rat.mul_pos z0 (Rat.natCast_pos.mpr n0))
  let W := mixedWidth B D C
  have var1 := dyadic_linear_budget N K z A W ((U.length:Rat)*(R+1)) z0 A0 size.1 size.2 jump cap1
  have var2 := dyadic_linear_budget N K z A W ((U.length:Rat)*(B:Rat)*R) z0 A0 size.1 size.2 jump cap2
  exact ⟨T,U,nd,support,C,C1,D,shape,counts,box,q,q,var1.1,var2.1,var1.2,var2.2⟩

end BHPT.Nibble
