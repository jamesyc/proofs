module
public import BHPT.EdgeFibrePair
public import BHPT.AtomDecompWrow

@[expose] public section

/-! Crude one-site totals are used only as a variance envelope for
the two-site pin test. The loss scale is independent of the number
of hubs and of the actual outcome of their matched injections. -/
namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample PinSample.Meter PinColor Binary AtomDecomposition
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M) {P : PinArray H} {w : SourceWeights H}
    {y z : Fin v} {a : Rat} {Q : Nat}

theorem one_tip (h : {h//h∈H}) (x : Fin v) :
    (B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip=x))≤1 := by
  rw [List.countP_eq_length_filter]
  let L := (B.fibre h).bank.filter (fun k => decide ((B.copyName k).tip=x))
  have nd : L.Nodup := List.filter_sublist.nodup (B.fibre h).distinct
  change L.length≤1
  by_cases empty : L=[]
  · simp [empty]
  obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil L empty
  have sub : L⊆[k] := by
    intro j u
    obtain ⟨p,t⟩ := List.mem_filter.mp m
    obtain ⟨q,r⟩ := List.mem_filter.mp u
    exact List.mem_singleton.mpr (B.fibre_tip_unique h q p
      ((of_decide_eq_true r).trans (of_decide_eq_true t).symm))
  exact nd.length_le_of_subset sub

theorem quota_drift (v0 : 0<v) (low : ∀ h∈H,v≤Q*h.pins) (w : SourceWeights H) (x : Fin v) :
    (v:Rat)*B.fixedDrift w x≤(Q:Rat)*((H.attach.map (fun h => Series (w h))).sum:Rat) := by
  rw [fixedDrift,cast_sum_nat,List.map_map,←rat_sum_map_scale,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h _
  let S := B.fibre h
  have q : v≤Q*S.bank.length := Nat.le_trans (low h.val h.property)
    (Nat.mul_le_mul_left Q S.enough)
  have d : 0<S.bank.length := by
    apply Nat.pos_of_ne_zero;intro e
    have a : S.bank.length=0 := by omega
    rw [a,Nat.mul_zero] at q
    omega
  have p : 0<(S.bank.length:Rat) := Rat.natCast_pos.mpr d
  have m := Rat.natCast_le_natCast.mpr q
  rw [Rat.natCast_mul] at m
  have hi := Rat.natCast_le_natCast.mpr (B.one_tip h x)
  rw [Rat.natCast_ofNat] at hi
  have f := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a:=v))
  rw [Rat.mul_one] at f
  have k := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans f m)
    (Rat.natCast_nonneg (a:=Series (w h)))
  apply Rat.le_of_mul_le_mul_right _ p
  let C := S.bank.countP (fun t => decide ((B.copyName t).tip=x))
  change (v:Rat)*((Series (w h):Rat)*(C:Rat)*(S.bank.length:Rat)⁻¹)*(S.bank.length:Rat)≤
    (Q:Rat)*(Series (w h):Rat)*(S.bank.length:Rat)
  rw [Rat.mul_assoc (v:Rat),Rat.mul_assoc ((Series (w h):Rat)*(C:Rat)),
    Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
  change (Series (w h):Rat)*((v:Rat)*(C:Rat))≤_ at k
  grind

theorem scalable_drift (v0 : 0<v) (low : ∀ h∈H,v≤Q*h.pins) (a0 : 0≤a)
    (size : (H.attach.map (fun h => Series (w h))).sum≤12*v*v)
    (ok : PairCover P w y z (a/(v:Rat))) :
    B.conditioned P≤2*(12*(Q:Rat)*a) := by
  have vp := Rat.natCast_pos.mpr v0
  have one (x : Fin v) : a/(v:Rat)*B.fixedDrift w x≤12*(Q:Rat)*a := by
    have m := Rat.natCast_le_natCast.mpr size
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at m
    have p := Rat.le_trans (B.quota_drift v0 low w x)
      (Rat.mul_le_mul_of_nonneg_left m Rat.natCast_nonneg)
    have q := Rat.mul_le_mul_of_nonneg_left p a0
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos vp vp)
    rw [show a/(v:Rat)*B.fixedDrift w x*((v:Rat)*(v:Rat))=
          (a/(v:Rat)*(v:Rat))*((v:Rat)*B.fixedDrift w x) by grind,
        Rat.div_mul_cancel (Rat.ne_of_gt vp)]
    grind
  refine Rat.le_trans (B.pair_drift ok) ?_
  rw [Rat.mul_add]
  have h := rat_add_le (one y) (one z)
  grind

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
