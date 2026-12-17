module
public import BHPT.SmallCoreHeavyNativePayment
public import BHPT.SmallCoreInternalReserve

@[expose] public section

/-! Degree-band transport and the nonsampled concentrated reserve on
the actual residual original-ticket multigraph. Pay only one block
charge, at heavy rank zero, after comparing exact coordinate minima. -/
namespace BHPT.SmallCore.Heavy
open BlockEligibility DiffuseOwner SampleFactorial.Tickets Internal
namespace NativePrimary
variable {F : Family b} {E : State F} {h : FullCore E} (P : NativePrimary h)

private theorem degree_band_remove {p : Nat} {α : Type} [DecidableEq α]
    (key : Fin p→α) (x : α) (spent : List (Fin p)) (t w : Rat)
    (cost : (bucket spent key x).length≤b)
    (before : t-w≤((bucket (List.finRange p) key x).length:Rat) ∧
      ((bucket (List.finRange p) key x).length:Rat)≤t+w) :
    t-(w+(b:Rat))≤((bucket ((List.finRange p).filter (fun f => decide (f∉spent))) key x).length:Rat) ∧
      ((bucket ((List.finRange p).filter (fun f => decide (f∉spent))) key x).length:Rat)≤t+(w+(b:Rat)) := by
  let L := (bucket (List.finRange p) key x).length
  let M := (bucket ((List.finRange p).filter (fun f => decide (f∉spent))) key x).length
  let D := (bucket spent key x).length
  have step := degree_after_removal key x spent
  change M≤L ∧ L≤M+D at step
  have a := Rat.natCast_le_natCast.mpr step.1
  have c := Rat.natCast_le_natCast.mpr step.2
  have z := Rat.natCast_le_natCast.mpr cost
  have b0 := Rat.natCast_nonneg (a:=b)
  change (M:Rat)≤(L:Rat) at a
  change (L:Rat)≤((M+D:Nat):Rat) at c
  rw [Rat.natCast_add] at c
  change (D:Rat)≤(b:Rat) at z
  change t-w≤(L:Rat) ∧ (L:Rat)≤t+w at before
  change t-(w+(b:Rat))≤(M:Rat) ∧ (M:Rat)≤t+(w+(b:Rat))
  constructor <;> grind

theorem paid_tail_count (x : Fin b) :
    (bucket P.spent (MultiLeaf.copies h.frames).right x).length≤b := by
  have equal : bucket P.spent (MultiLeaf.copies h.frames).right x =
      bucket P.spent (MultiLeaf.copies h.frames).left x := by
    unfold bucket
    apply List.filter_congr
    intro e em
    rw [P.every_spent_primary e em]
  rw [equal]
  exact P.paid_primary_count x

theorem residual_degree_band (t w : Rat) (before : (MultiLeaf.copies h.frames).DegreeBand t w) :
    (residualGraph h.frames (P.paid.map Prod.fst)).DegreeBand t (w+(b:Rat)) := by
  rw [P.paid_ids]
  rcases before with ⟨left,right⟩
  constructor
  · intro x
    unfold residualGraph
    rw [BipartiteCopies.restrict_left]
    exact degree_band_remove _ x P.spent t w (P.paid_primary_count x) (left x)
  · intro x
    unfold residualGraph
    rw [BipartiteCopies.restrict_right]
    exact degree_band_remove _ x P.spent t w (P.paid_tail_count x) (right x)

/-- Real reserve with perfect matching layers, on the graph obtained
by removing exactly the paid original IDs. -/
theorem reserve_from_minima (size : 2^r≤b) (k : Fin r→Nat) (d : Nat)
    (enough : ∀ i j,k j+(if j.val=0 then b else 0)≤
      (roleCopies (MultiLeaf.copies h.frames) size i j).length)
    (fits : d≤mass (List.finRange r) k) :
    Nonempty ((residualGraph h.frames (P.paid.map Prod.fst)).Reserve d) := by
  rw [P.paid_ids,←P.paid_spent_residual]
  obtain ⟨A⟩ := P.target_reserve_after_internal size k d enough fits
  obtain ⟨layers⟩ := (P.live.restrict A.copies).regular_layers d
    (fun x => (BipartiteCopies.restrict_left P.live A.copies x).trans (A.leftExact x))
    (fun x => (BipartiteCopies.restrict_right P.live A.copies x).trans (A.rightExact x))
  exact ⟨⟨A,layers⟩⟩

end NativePrimary

namespace Raw
open SafePairs BlockEligibility.Weighted.Hybrid.TinyTape
variable {F : Family b} {θ : Rat} {n r : Nat}
variable (count : ∀ i,(heavyList (F i) θ n).length=r)

private theorem weightList_ne (reference : Fin b) (j : Fin r) :
    (List.finRange b).map (fun i => weight F θ n r count i j)≠[] :=
  List.ne_nil_of_mem (List.mem_map.mpr ⟨reference,List.mem_finRange _,rfl⟩)

def minimumRank (reference : Fin b) (j : Fin r) : Nat :=
  ((List.finRange b).map (fun i => weight F θ n r count i j)).min (weightList_ne count reference j)

theorem minimum_rank_attained (reference : Fin b) (j : Fin r) :
    ∃ i,weight F θ n r count i j=minimumRank count reference j := by
  obtain ⟨i,_,eq⟩ := List.mem_map.mp (List.min_mem (weightList_ne count reference j))
  exact ⟨i,eq⟩

theorem minimum_rank_le (reference i : Fin b) (j : Fin r) :
    minimumRank count reference j≤weight F θ n r count i j :=
  List.min_le_of_mem (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

def residualMinimum (reference : Fin b) (j : Fin r) : Nat :=
  minimumRank count reference j-(if j.val=0 then b else 0)

theorem native_large_heavy_reserve
    (size : 2^r≤b) {E : State F} (h : FullCore E)
    (kept : ((rawRoster F θ n r count).initial size).KeepsOriginal E) (P : NativePrimary h)
    (reference : Fin b) (pos : 0<r) (θ0 : 0<θ) (n0 : 0<n)
    (t0 : 0≤exactMean F) (upper : (F reference).size≤2*n)
    (same : ∀ i j,rankClass F θ n r count i j=rankClass F θ n r count reference j)
    (largeReference : (70:Rat)/100*exactMean F≤guestMass F θ n r count reference)
    (room : (b:Rat)+2*θ*(n:Rat)≤(5:Rat)/100*exactMean F)
    (primary : ∀ i,b≤weight F θ n r count i ⟨0,pos⟩) :
    Nonempty ((residualGraph h.frames (P.paid.map Prod.fst)).Reserve (reserveSize (exactMean F))) := by
  let k := residualMinimum count reference
  let j0 : Fin r := ⟨0,pos⟩
  have atZero : b≤minimumRank count reference j0 := by
    obtain ⟨i,hi⟩ := minimum_rank_attained count reference j0
    rw [←hi]
    exact primary i
  have net (j : Fin r) : k j+(if j.val=0 then b else 0)=minimumRank count reference j := by
    by_cases hz : j.val=0
    · have eq : j=j0 := Fin.ext hz
      subst j
      exact Nat.sub_add_cancel atZero
    · simp [k,residualMinimum,hz]
  have capacity (i : Fin b) (j : Fin r) :
      k j+(if j.val=0 then b else 0)≤(roleCopies (MultiLeaf.copies h.frames) size i j).length := by
    rw [net,native_role_count count size h kept]
    exact minimum_rank_le count reference i j
  have minsum :
      guestMass F θ n r count reference≤
        rowMass (List.finRange r) (fun j => (minimumRank count reference j:Rat))+
          (θ*θ*(n:Rat))*(r:Rat) := by
    apply Rat.le_trans (rowMass_le (List.finRange r) _ (fun j =>
      (minimumRank count reference j:Rat)+θ*θ*(n:Rat)) ?_)
    · rw [rowMass_add,rowMass_const,List.length_finRange]
      exact Rat.le_refl
    · intro j _
      obtain ⟨i,hi⟩ := minimum_rank_attained count reference j
      rw [←hi]
      exact Rat.le_of_lt (same_rank_spread F θ n r count θ0 n0 i reference j (same i j)).2
  have rd := heavy_count_bound F θ n r count reference n0 θ0 (h.size reference) upper
  have w0 := Rat.mul_pos (Rat.mul_pos θ0 θ0) (Rat.natCast_pos.mpr n0)
  have w := Rat.mul_le_mul_of_nonneg_left rd (Rat.le_of_lt w0)
  have canc : θ*θ*(n:Rat)*(2/θ)=2*θ*(n:Rat) := by
    calc
      _ = (2/θ*θ)*θ*(n:Rat) := by rw [Rat.mul_comm _ (2/θ),←Rat.mul_assoc,←Rat.mul_assoc]
      _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt θ0)]
  rw [canc] at w
  have fee : rowMass (List.finRange r) (fun j : Fin r => if j.val=0 then (b:Rat) else 0)=(b:Rat) := by
    have action (j : Fin r) :
        (if j.val=0 then (b:Rat) else 0)=(if j0=j then (b:Rat) else 0) := by
      have a : j.val=0↔j0=j := ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
      simp only [a]
    rw [rowMass_congr _ _ _ (fun j _ => action j),rowMass_point _ (List.nodup_finRange _),
      ite_eq_left (List.mem_finRange _)]
  have invoice : rowMass (List.finRange r) (fun j => (minimumRank count reference j:Rat)) =
       ((mass (List.finRange r) k):Rat)+(b:Rat) := by
    have convert (j : Fin r) : (minimumRank count reference j:Rat)=
        (k j:Rat)+(if j.val=0 then (b:Rat) else 0) := by
      have h := congrArg (fun x : Nat => (x:Rat)) (net j)
      rw [Rat.natCast_add] at h
      by_cases e : j.val=0 <;> simpa [e] using h.symm
    rw [rowMass_congr _ _ _ (fun j _ => convert j),rowMass_add,rowMass_nat,fee]
  rw [invoice] at minsum
  have goal := reserve_size_lower (exactMean F) t0
  have fits : reserveSize (exactMean F)≤mass (List.finRange r) k :=
    Rat.natCast_le_natCast.mp (by grind)
  exact P.reserve_from_minima size k _ capacity fits

/-- Integrated nonsampled endgame once the actual full core is
placed with the required prepayment degree band. -/
theorem native_pay_and_reserve
    (size : 2^r≤b) {E : State F} (h : FullCore E)
    (kept : ((rawRoster F θ n r count).initial size).KeepsOriginal E)
    (reserved : E.Reserved) (unique : E.DistinctOriginal) (nonrecip : E.Nonreciprocal)
    (ρ δ : Rat) (θ0 : 0<θ) (θρ : θ≤ρ) (n0 : 0<n) (t0 : 0≤exactMean F)
    (reference : Fin b) (upper : (F reference).size≤2*n)
    (concentrated : ∀ i,∃ x∈(F i).coreLabels, ρ*(n:Rat)<(DiffuseOwner.tipCount (F i) x:Rat))
    (small : (b:Rat)≤ρ*(n:Rat))
    (same : ∀ i j,rankClass F θ n r count i j=rankClass F θ n r count reference j)
    (largeReference : (70:Rat)/100*exactMean F≤guestMass F θ n r count reference)
    (room : (b:Rat)+2*θ*(n:Rat)≤(5:Rat)/100*exactMean F)
    (before : (MultiLeaf.copies h.frames).DegreeBand (exactMean F) (δ*exactMean F-(b:Rat))) :
    ∃ P : NativePrimary h,
      (MultiLeaf.oldNames h.frames ++ P.paid.map NativePrimary.paidName).Perm
        ((Edge.graphComplete b).edges.map Subtype.val) ∧
      (residualGraph h.frames (P.paid.map Prod.fst)).DegreeBand (exactMean F) (δ*exactMean F) ∧
      Nonempty ((residualGraph h.frames (P.paid.map Prod.fst)).Reserve (reserveSize (exactMean F))) := by
  obtain ⟨P⟩ := native_pay_primary count size h kept nonrecip ρ θρ concentrated small
  obtain ⟨pos,_⟩ := primary_greater F θ n r count reference ρ θρ (concentrated reference)
  have primary (i : Fin b) : b≤weight F θ n r count i ⟨0,pos⟩ := by
    obtain ⟨_,a⟩ := primary_greater F θ n r count i ρ θρ (concentrated i)
    exact Rat.natCast_le_natCast.mp (Rat.le_trans small (Rat.le_of_lt a))
  have band := NativePrimary.residual_degree_band P _ _ before
  rw [Rat.sub_add_cancel] at band
  exact ⟨P,NativePrimary.paid_exact_partition P reserved unique,band,
    native_large_heavy_reserve count size h kept P reference pos θ0 n0 t0 upper same largeReference room primary⟩

end Raw
end BHPT.SmallCore.Heavy
