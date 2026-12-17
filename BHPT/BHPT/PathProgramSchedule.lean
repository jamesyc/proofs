module
public import BHPT.PathProgramRoster

@[expose] public section
/-! Forced parity seeds add two possible skeleton generators.
Subtracting the actual hubs from the skeleton (rather than bounding
all skeleton vertices as nonhubs) absorbs both, so the same
per-guest sparse budget and all its downstream scales suffice. -/
namespace BHPT.AtomPrep.Parity.Program
open PinMerge TerminalMoments Decomp Decomp.Stage
variable {v g K w l n E : Nat} {F : Family g} {W : Batch F} (S : Program W K w l v)

theorem path_sites_per_guest (i : Fin g) :
    (S.D i).nonhubIDs.length ≤ skeletonPerGuest v w K := by
  let T := S.D i
  let skip := fun x => decide (x∉T.hubs)
  have inH : T.hubs ⊆ T.skeleton.filter (fun x => !skip x) := by
    intro a u
    exact List.mem_filter.mpr ⟨(S.sound i).hubsInside u,by simp [skip,u]⟩
  have h := List.Nodup.length_le_of_subset (S.sound i).hubsDistinct inH
  change T.hubs.length≤_ at h
  have len : T.nonhubIDs.length+(T.skeleton.filter (fun x => !skip x)).length=T.skeleton.length :=
    Graph.length_filter_split T.skeleton skip
  have t : T.skeleton.length≤4*(T.hubs.length+3) := (S.plans i).skeleton_bound
  have b : T.hubs.length≤hubQuota w K v := (S.priced i).hubCount
  have eight : 8≤hubQuota w K v := by
    have y := Nat.pow_le_pow_left (Nat.le_max_left 2 v.log2) 10
    have z := Nat.le_mul_of_pos_left ((max 2 v.log2)^10) (show 0<2^(hubLevels w K) from Nat.pow_pos (by decide))
    unfold hubQuota hubDivisor logPower
    omega
  change T.nonhubIDs.length≤4*(hubQuota w K v+1)
  omega

theorem path_schedule_count (flag : Fin g→Bool) :
    (S.D.nonhubSites.map Sigma.fst).countP flag =
      ((List.finRange g).map fun i =>
        if flag i then (S.D i).nonhubIDs.length else 0).sum := by
  unfold AtomDecomposition.nonhubSites AtomDecomposition.gatherSites
  rw [List.map_flatMap,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [List.map_map,Function.comp_def,List.countP_map]
  cases flag i
  · simp only [Bool.false_eq_true,ite_false]
    exact List.countP_eq_zero.mpr (by simp)
  · simp only [ite_true]
    exact List.countP_eq_length.mpr (by simp)

theorem path_schedule_bound (flag : Fin g→Bool) :
    (S.D.nonhubSites.map Sigma.fst).countP flag ≤
      (List.finRange g).countP flag*skeletonPerGuest v w K := by
  rw [S.path_schedule_count flag,←sum_if_const_nat]
  apply DegreeLedger.sum_map_le
  intro i _
  cases flag i
  · simp
  · simpa only [ite_true] using S.path_sites_per_guest i

theorem path_schedule_each (i : Fin g) :
    (S.D.nonhubSites.map Sigma.fst).countP (fun j => decide (i=j))≤skeletonPerGuest v w K := by
  have h := S.path_schedule_bound (fun j => decide (i=j))
  have one : (List.finRange g).countP (fun j => decide (i=j))=1 := by
    rw [List.countP_eq_length_filter]
    have eq : ((List.finRange g).filter fun j => decide (i=j)).Perm [i] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
        (fun j => by simp [eq_comm])
    exact eq.length_eq
  rwa [one,Nat.one_mul] at h

theorem path_schedule_total :
    (S.D.nonhubSites.map Sigma.fst).length≤g*skeletonPerGuest v w K := by
  have h := S.path_schedule_bound (fun _ => true)
  have eq {α : Type} (L : List α) : L.countP (fun _ => true)=L.length := List.countP_eq_length.mpr (by simp)
  rwa [eq,eq,List.length_finRange] at h

theorem path_schedule_exception {Z : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook Z n E a M L) (D : Nat) (cap : ∀ x,(rosterIncidence Z (.inl x)).length≤D) :
    (S.D.nonhubSites.map Sigma.fst).countP (exceptionalRosterGuest Z J.pin.exceptional)≤
      E*D*skeletonPerGuest v w K := by
  let flag := exceptionalRosterGuest Z J.pin.exceptional
  have incl : ((List.finRange g).filter flag) ⊆ J.badGuests := by
    intro i m
    have e : flag i=true := (List.mem_filter.mp m).2
    unfold flag exceptionalRosterGuest at e
    obtain ⟨h,mh,pr⟩ := List.any_eq_true.mp e
    obtain ⟨hi,hz⟩ := of_decide_eq_true pr
    exact List.mem_flatMap.mpr ⟨h.site,hz,List.mem_map.mpr
      ⟨h,List.mem_filter.mpr ⟨mh,decide_eq_true rfl⟩,hi⟩⟩
  have high : (List.finRange g).countP flag≤E*D := by
    rw [List.countP_eq_length_filter]
    exact Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter _) incl) (J.few_bad cap)
  exact Nat.le_trans (S.path_schedule_bound flag) (Nat.mul_le_mul_right _ high)


theorem path_skeleton_plan
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (v8 : 8≤v) (hosts : g≤2*v)
    (D r C j : Nat) (deg : ∀ x,(rosterIncidence H x).length≤D)
    (cut : skeletonMassCutoff C j 2≤v)
    (geom : let z := C*(v.log2.log2+1)^j
      D≤2^z ∧ (32*skeletonPerGuest v w K)≤2^z ∧ r≤z ∧
        E*D*skeletonPerGuest v w K≤2^z ∧ E≤2^z) :
    ∃ P : SkeletonPlan H (S.D.nonhubSites.map Sigma.fst),
      P.radius=r ∧ P.cap=32*skeletonPerGuest v w K ∧ P.fixedDegree=D ∧
      P.perGuest=skeletonPerGuest v w K ∧ P.pocket=J.pin.exceptional ∧
      P.weight=(fun _ => (J.law none).first) := by
  let Q := skeletonPerGuest v w K
  let B := v/8
  have q0 : 0<Q := by unfold Q skeletonPerGuest; omega
  have sat : v≤16*B := by
    have b0 : 0<B := Nat.div_pos v8 (by decide)
    have e := Nat.mod_add_div v 8
    have m := Nat.mod_lt v (show 0<8 by decide)
    change v%8+8*B=v at e
    omega
  have use : (S.D.nonhubSites.map Sigma.fst).length≤B*(32*Q) := by
    have u := Nat.le_trans (S.path_schedule_total) (Nat.mul_le_mul_right Q hosts)
    have t := Nat.mul_le_mul_right (2*Q) sat
    have u' : 2*v*Q=v*(2*Q) := by ac_rfl
    have t' : (16*B)*(2*Q)=B*(32*Q) := by
      change (16*B)*(2*Q)=B*((16*2)*Q)
      ac_rfl
    rw [u'] at u
    rw [t'] at t
    exact Nat.le_trans u t
  have satR : (B:Rat)*(2:Rat)≤(v:Rat)/4 := by
    have b := Nat.div_mul_le_self v 8
    change B*8≤v at b
    have c := Rat.natCast_le_natCast.mpr b
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def] at c ⊢
    have d := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
    have e : (8:Rat)*(4:Rat)⁻¹=2 := by decide +kernel
    rwa [Rat.mul_assoc,e] at d
  obtain ⟨d,cap,rb,e,p⟩ := geom
  have per : Q≤2^(C*(v.log2.log2+1)^j) := by change 32*Q≤_ at cap; omega
  have mass := skeleton_mass_room_from_cutoff C j 2 (by decide) v cut D Q (32*Q) r (E*D*Q)
    J.pin.exceptional.length B ⟨d,per,cap,rb,e,Nat.le_trans J.pin.exceptional_bound p⟩ satR
  refine ⟨⟨r,32*Q,Nat.mul_pos (by decide) q0,D,Q,B,E*D*Q,
    exceptionalRosterGuest H J.pin.exceptional,J.pin.exceptional,2,by decide,fun _ => (J.law none).first,
    ?_,fun _ => (J.law none).first_sum,deg,S.path_schedule_each,
    S.path_schedule_exception J D (fun x => deg (.inl x)),use,mass⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i y
  have p := J.marginals none y (J.normal_all y)
  exact ⟨Rat.le_trans a0 p.1,Rat.le_trans p.2.1 (by grind)⟩

end BHPT.AtomPrep.Parity.Program
