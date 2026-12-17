module
public import BHPT.SmallCoreActualRestRate

@[expose] public section
namespace BHPT.SmallCore.Regular
open Layout SafePairs SafePairs.Native SlotJoin Paper Assisted
namespace Layout
variable {F : Family g} {D M : List (Fin g)} {G : Family (m+1)} {n R p t k : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def frontIds (r : RosterSource F G) := (excluded F m D).flatMap r.bin ++ r.extras

theorem party_queue (r : RosterSource F G) (nd : M.Nodup) (sub : M⊆D)
    (hit : ∀ i,slot F m i∈excluded F m D → i∈frontIds (D:=D) r)
    (small : ∀ i,i∉M → (F i).coreCount≤t)
    (piv : ∀ i∈D,i∉M → tall F n i=true)
    (out : ∀ i∈frontIds (D:=D) r,slot F m i∉excluded F m D → tall F n i≠true ∧ k≤n)
    (room : 2+5*t+101*(frontIds (D:=D) r).length+width n R≤Z.dedicatedLabels.length) :
    Nonempty (Z.PartyQueue r M t k) := by
  let B := frontIds (D:=D) r
  have whole : (B++Z.roster.debris.flatMap r.bin).Perm (Z.specialRoster r) := by
    simp only [B,frontIds,specialRoster,List.flatMap_append,List.append_assoc]
    exact List.perm_append_comm.append_left _
  have clean : B.Nodup := (List.nodup_append.mp (whole.nodup_iff.mpr
    (List.nodup_append.mp (Z.special_donor_unique r)).2.1)).1
  let test := fun i => decide (i∈M)
  let L := B.filter (fun i => !test i)
  have key (i) : i∈L ↔ i∈B ∧ i∉M := by simp [L,test]
  have split : M.Perm (B.filter test) := by
    apply (List.perm_ext_iff_of_nodup nd (List.Nodup.sublist List.filter_sublist clean)).mpr
    intro i
    simp only [test,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨hit i ((excluded_iff ..).mpr ⟨i,sub h,rfl⟩),h⟩,And.right⟩
  have perm : (M++L).Perm B := (split.append_right _).trans (List.filter_append_perm test B)
  refine ⟨⟨L,(perm.append_right _).trans whole,fun i h => small i ((key i).mp h).2,?_,?_,?_,?_⟩⟩
  · intro i h a
    exact Classical.byContradiction fun b => (out i ((key i).mp h).1 b).1 a
  · intro i h a
    exact (out i ((key i).mp h).1 a).2
  · intro x h
    obtain ⟨i,hi,rfl⟩ := (excluded_iff ..).mp h
    by_cases e : i∈M
    · exact .inl ⟨i,e,rfl⟩
    exact .inr ⟨i,(key i).mpr ⟨hit i h,e⟩,rfl,piv i hi e⟩
  · have lt : L.length≤(frontIds (D:=D) r).length := List.length_filter_le _ _
    omega

private theorem flat_length {α β : Type} (f : α→List β) (b : Nat)
    (len : ∀ x,(f x).length≤b) (l : List α) : (l.flatMap f).length≤b*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := len a
    omega

theorem far_queue (A : Far F M n m R δ β η p)
    (s : SortedInput F n m) (nd : M.Nodup) (small : ∀ i,i∉M → (F i).coreCount≤t)
    (room : 2+5*t+101*(4*M.length)+width n R≤A.plan.dedicatedLabels.length) :
    Nonempty (A.plan.PartyQueue (RosterSource.far A.joined) M t k) := by
  have key (i) : i∈frontIds (D:=M) (RosterSource.far A.joined) ↔
      slot F m i∈excluded F m M := by simp [frontIds,RosterSource.far]
  apply A.plan.party_queue _ nd (fun _ h => h) (fun i => (key i).mpr) small
    (fun _ h e => (e h).elim) (fun i h e => (e ((key i).mp h)).elim)
  have u := flat_length (RosterSource.far A.joined).bin 4 s.four (excluded F m M)
  have v := excluded_le F m M
  rw [frontIds,List.length_append,show (RosterSource.far A.joined).extras=[] from rfl,List.length_nil]
  omega

theorem near_queue (A : Near F M n m R κ δ β p)
    (nd : M.Nodup) (small : ∀ i,i∉M → (F i).coreCount≤t)
    (room : 2+5*t+101*(M.length+2*A.origins.extras.length)+width n R≤A.plan.dedicatedLabels.length) :
    Nonempty (A.plan.PartyQueue (RosterSource.near A.origins) M t n) := by
  let W := A.origins
  let flags := flagged F n W M
  apply A.plan.party_queue _ nd (fun _ h => List.mem_append_left _ h) _ small
  · intro i h e
    exact (List.mem_filter.mp ((List.mem_append.mp h).resolve_left e)).2
  · intro i h e
    refine ⟨fun hi => ?_,Nat.le_refl _⟩
    rcases List.mem_append.mp h with first|extra
    · obtain ⟨x,xm,eq⟩ := List.mem_flatMap.mp first
      have same : i=W.first x := List.mem_singleton.mp eq
      apply e
      rw [same,slot,W.in_bin];exact xm
    exact e ((excluded_iff ..).mpr ⟨i,List.mem_append_right _ (List.mem_filter.mpr ⟨extra,hi⟩),rfl⟩)
  · have u := flat_length (RosterSource.near W).bin 1 (fun x => Nat.le_refl _) (excluded F m flags)
    have v := excluded_le F m flags
    have a : flags.length≤M.length+W.extras.length := by
      rw [show flags=M++W.extras.filter (tall F n) from rfl,List.length_append]
      exact Nat.add_le_add_left (List.length_filter_le ..) _
    rw [frontIds,List.length_append]
    change 2+5*t+101*((List.flatMap (RosterSource.near W).bin (excluded F m flags)).length+
      W.extras.length)+width n R≤_
    change 2+5*t+101*(M.length+2*W.extras.length)+width n R≤_ at room
    omega
  · intro i h
    by_cases hx : i∈W.extras
    · exact List.mem_append_right _ hx
    have first := Classical.byContradiction (fun b => hx ((W.extras_iff i).mpr b))
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,h,List.mem_singleton.mpr first.symm⟩)

end Layout
namespace Paper
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
open DiffuseOwner.SampleSchedule.Plan

def actualScale := max (2*R^2) (max (2*10^220) (10^112*(64*intensity R)))
def actualFarK (n : Nat) := 2*n-n/κ

private theorem budget_width {n r : Nat} (rp : 0<r) : coreBudget n r≤width n r := by
  let q := BlockClass.blockQ r
  have q0 := BlockClass.blockQ_pos rp
  have den : 2*q≤coreDen q r := by
    unfold coreDen
    have pow := Nat.pow_pos (n:=100) rp
    have le : 2≤22000*r^100 := by omega
    exact Nat.mul_le_mul_right _ le
  have bprod : coreBudget n r*coreDen q r≤n := Nat.div_mul_le_self _ _
  have p := Nat.le_trans (Nat.mul_le_mul_left (coreBudget n r) den) bprod
  have cand := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<2) q0)).mpr p
  change coreBudget n r≤2*(n/(2*BlockClass.blockQ r))
  omega

variable {g n e₀ n₀ : Nat} {F : Family g} (U : NormalLedger F n e₀)
  (e : actualScale≤e₀) (large : jointOrder n₀≤n) (u : actualScale≤n)
private theorem lower : 2*10^220≤actualScale :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)

include e in
private theorem density : actualScale≤jointDensity e₀ := Nat.le_trans e (Nat.le_max_left ..)

include e large in
theorem actual_giants : 10^220*U.giantNames.length≤n := by
  have size := Nat.le_trans (Nat.le_max_left ..) (joint_order_ok n₀ large).1
  have n0 := ((rates (joint_density_ok e₀).1).setup size).npos
  have ee := Nat.le_trans lower (density e)
  have ep := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (by decide) ee)
  let A := mass (marked U.marked) (sizes U.regular)
  have a : (A:Rat)≤gap (jointDensity e₀)*(n:Rat)*(n:Rat) :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)) U.ledger.light
  have p := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt ep)
  rw [←Rat.mul_assoc _ (gap _ * (n:Rat)),←Rat.mul_assoc _ (gap _)] at p
  unfold gap at p
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ep),Rat.one_mul] at p
  have bound : jointDensity e₀*A≤n*n := Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using p)
  apply Nat.le_of_mul_le_mul_right _ n0
  rw [Nat.mul_assoc,RawLedger.giantNames,U.ledger.original_ids.1]
  refine Nat.le_trans (Nat.mul_le_mul_left _ U.ledger.giant_mass) ?_
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ee) bound

include e u in
theorem actual_passive :
    ((passiveCount U:Nat):Rat)≤BlockClass.theta R*(n:Rat) ∧
    10^112*(64*intensity R*passiveCount U)≤2*n := by
  have n0 := Nat.lt_of_lt_of_le (by decide : 0<2*10^220) (Nat.le_trans lower u)
  have ep := Nat.lt_of_lt_of_le (by decide : 0<2*10^220) (Nat.le_trans lower (density e))
  have ok (b : Nat) (h : b≤actualScale) : b*passiveCount U≤2*n :=
    U.passive_stock_scale n0 ep b (Nat.le_trans h (density e)) (Nat.le_trans h u)
  constructor
  · have pr := ok (2*R^2) (Nat.le_max_left ..)
    rw [Nat.mul_assoc] at pr
    have rp : 0<((R^2:Nat):Rat) := Rat.natCast_pos.mpr (by decide +kernel)
    rw [BlockClass.theta_inverse]
    apply Rat.le_of_mul_le_mul_left _ rp
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt rp),Rat.one_mul,←Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.le_of_mul_le_mul_left pr (by decide))
  rw [←Nat.mul_assoc]
  exact ok _ (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

variable {m p : Nat} {H : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G H D n R δ β p qual)
theorem actual_width : 10^220*(Z.roster.debris.length+width n R)≤n := by
  have c : ((10^220:Nat):Rat)*BlockClass.theta R≤1 := by decide +kernel
  have l := Rat.mul_le_mul_of_nonneg_left Z.roster.small (Rat.natCast_nonneg (a:=10^220))
  rw [←Rat.mul_assoc,←Rat.natCast_mul] at l
  have t := Rat.mul_le_mul_of_nonneg_right c (Rat.natCast_nonneg (a:=n))
  rw [Rat.one_mul] at t
  exact Rat.natCast_le_natCast.mp (Rat.le_trans l t)

theorem actual_dedicated (h : Nat) (hp : 0<h) (b : gap h≤β) :
    n≤10*h*Z.dedicatedLabels.length := by
  have kpos := Rat.natCast_pos.mpr hp
  have one : (h:Rat)*gap h=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt kpos)
  have q := Rat.mul_le_mul_of_nonneg_right b (Rat.natCast_nonneg (a:=n))
  have lift := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans q Z.chosen.low) (Rat.le_of_lt kpos)
  rw [←Rat.mul_assoc,one,Rat.one_mul] at lift
  have a := Z.bank.giant.1
  have w : (Z.chosen.donors.flatten.length:Rat)≤10*(Z.bank.dedicated.flatten.length:Rat) := by grind
  have l := Rat.mul_le_mul_of_nonneg_left w (Rat.le_of_lt kpos)
  rw [dedicatedLabels,List.length_map]
  apply Rat.natCast_le_natCast.mp
  push_cast
  grind

theorem actual_fringe (a : Nat) (b : (a:Rat)*(3*β)≤1) : a*Z.fringeLabels.length≤n := by
  have w := Rat.mul_le_mul_of_nonneg_left Z.fringe_bound (Rat.natCast_nonneg (a:=a))
  rw [←Rat.mul_assoc,←Rat.natCast_mul] at w
  have h := Rat.mul_le_mul_of_nonneg_right b (Rat.natCast_nonneg (a:=n))
  rw [Rat.one_mul] at h
  exact Rat.natCast_le_natCast.mp (Rat.le_trans w h)

theorem actual_ledger_margin {p : Nat} {D : List (Fin U.count)} {G : Family (binTop U+1)}
    {qual : Fin (binTop U+1)→Bool} {k : Nat}
    (A : Layout G (sort_family U.regular) D n R δ β p qual)
    (hp : p=passiveCount U) (b : farRate≤β) (e : actualScale≤e₀) (u : actualScale≤n)
    (sc : Scale n R δ) (lk : n≤k) (hk : k≤4*n) :
    (p:Rat)≤BlockClass.theta R*(n:Rat) ∧
    0<n/(100*10^100) ∧
    A.roster.debris.length*k ≤ n/(100*10^100)*(A.restLabels.length/100) ∧
    2*(p+A.roster.debris.length)≤k := by
  subst p
  have pas := (actual_passive U e u).1
  have big := Nat.le_trans lower u
  have dn : 100*10^100≤n := by omega
  have budget := actual_rest_tip_margin A b sc (by decide : 0<10^100) dn (by decide)
  refine ⟨pas,Nat.div_pos dn (by decide),?_,?_⟩
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hk) budget
  have h := Rat.mul_le_mul_of_nonneg_left pas (Rat.natCast_nonneg (a:=4))
  rw [←Rat.mul_assoc,←Rat.natCast_mul] at h
  have x := Rat.mul_le_mul_of_nonneg_right
    (show ((4:Nat):Rat)*BlockClass.theta R≤1 by decide +kernel) (Rat.natCast_nonneg (a:=n))
  rw [Rat.one_mul] at x
  have pp := Rat.natCast_le_natCast.mp (Rat.le_trans h x)
  have w := actual_width A
  omega

theorem far_load_bound {a n : Nat} (l : κ*a+n≤2*(κ*n)) : a≤actualFarK n := by
  have h : κ*(a+n/κ) ≤ κ*(2*n) := by
    rw [Nat.mul_add,Nat.mul_left_comm κ 2]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_div_le _ _) _) l
  exact Nat.le_sub_of_add_le (Nat.le_of_mul_le_mul_left h (by decide +kernel))

private theorem far_space {n a b c : Nat} (l : 10^110*a≤n) (h : 10^112*b≤2*n)
    (hc : c+a=2*n+1) : actualFarK n+b≤c := by
  unfold actualFarK κ
  omega

private theorem near_space {n a b c : Nat} (l : 100*a≤n) (h : 10^112*b≤2*n)
    (hc : c+a=2*n+1) : n+b≤c := by omega

private theorem near_room {n m p w a f v : Nat} (big : 2*10^220≤n)
    (host : m+1+p=2*n+1) (ww : 10^220*w≤n) (gg : 10^220*a≤n)
    (few : f≤2*(m+1)/κ+3) (d : n≤10*10^60*v) :
    2+5*w+101*(a+2*f)+w≤v := by
  unfold κ at few
  omega

private theorem far_room_aux {n w a v : Nat} (big : 2*10^220≤n)
    (ww : 10^220*w≤n) (gg : 10^220*a≤n) (d : n≤10*10^200*v) :
    2+5*w+101*(4*a)+w≤v := by omega

include large in
theorem small_others : ∀ i,i∉U.giantNames → (sort_family U.regular i).coreCount≤width n R := by
  intro i im
  have a := U.ledger.original_ids.2 i im
  unfold Tree.coreExcess at a
  have order := (joint_order_ok n₀ large).1
  have rp := ((rates (joint_density_ok e₀).1).setup (Nat.le_trans (Nat.le_max_left ..) order)).Rpos
  have h := bounded_core rp (Nat.le_trans (Nat.le_max_right ..) order)
  exact Nat.le_trans (by omega : (sort_family U.regular i).coreCount≤coreBudget n R) (budget_width rp)

include large in
theorem special_rates {D : List (Fin U.count)} {G : Family (binTop U+1)}
    {qual : Fin (binTop U+1)→Bool} {d k : Nat}
    (A : Layout G (sort_family U.regular) D n R δ β (passiveCount U) qual)
    (thin : 100*A.fringeLabels.length≤n) (b : 30*β≤1) (nk : n≤k)
    (room : k+64*intensity R*passiveCount U≤A.regLabels.length) (dp : 3≤d) :
    Nonempty (SpecialRates U A d k) := by
  have r := rates (joint_density_ok e₀).1
  obtain ⟨order,_,low⟩ := joint_order_ok n₀ large
  have size := Nat.le_trans (Nat.le_max_left ..) order
  have q := r.setup size
  obtain ⟨host,s⟩ := U.ledger.input r size
  have global : totalEdges (sort_family U.regular)≤n*(2*n+1) := by
    rw [sort_total_edges,Nat.mul_comm n (2*n+1),←U.ledger.full]
    exact Nat.le_add_right _ _
  obtain ⟨a⟩ := orient_excluded D s (r.far_room U.ledger size host) global
  have pos : 1≤lowTh R n :=
    Nat.div_pos (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (LowCuts.nCut low))
      (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (den_min q.Rpos))
  exact ⟨⟨a,s,rfl,host,q.npos,pos,by unfold reserve; omega,thin,b,nk,room,dp⟩⟩

theorem core_of_actual (n e₀ n₀ : Nat) (large : jointOrder n₀≤n)
    (e : actualScale≤e₀) (u : actualScale≤n)
    (far : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (_light : ∀ x,κ*load (sort_family U.regular) (binTop U) x+n≤2*(κ*n))
      (A : FarLayout U),Nonempty (A.plan.DebrisLedger (RosterSource.far A.joined) farHeight (actualFarK n)))
    (near : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (A : NearLayout U),Nonempty (A.plan.DebrisLedger (RosterSource.near A.origins) nearHeight n)) :
    NormalCoreBranch (coreFactor e₀) n := by
  have r := rates (joint_density_ok e₀).1
  have size := Nat.le_trans (Nat.le_max_left ..) (joint_order_ok n₀ large).1
  have q := r.setup size
  apply core_of_special n e₀ n₀ large
  · intro g F U light A
    obtain ⟨J⟩ := far U light A
    obtain ⟨host,s⟩ := U.ledger.input r size
    have thin := actual_fringe A.plan (10^110) (by decide +kernel)
    have space := far_space thin (actual_passive U e u).2 (A.plan.regular_cover_count.trans host)
    obtain ⟨M⟩ := special_rates U large A.plan (by omega) (by decide +kernel)
      (by unfold actualFarK;have := Nat.div_le_self n κ;omega) space (show 3≤farHeight by decide +kernel)
    have ww := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (actual_width A.plan)
    have room := far_room_aux (Nat.le_trans lower u) ww (actual_giants U e large)
      (actual_dedicated A.plan (10^200) (by decide) Rat.le_refl)
    obtain ⟨Q⟩ := far_queue (k:=actualFarK n) A s U.giantNames_nodup (small_others U large) room
    exact M.realize Q J q.wpos
  · intro g F U A
    obtain ⟨J⟩ := near U A
    obtain ⟨host,s⟩ := U.ledger.input r size
    have thin := actual_fringe A.plan 100 (by decide +kernel)
    have space := near_space thin (actual_passive U e u).2 (A.plan.regular_cover_count.trans host)
    obtain ⟨M⟩ := special_rates U large A.plan thin (by decide +kernel)
      (Nat.le_refl _) space (show 3≤nearHeight by decide +kernel)
    have ww := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (actual_width A.plan)
    have room := near_room (Nat.le_trans lower u) host ww (actual_giants U e large) A.few
      (actual_dedicated A.plan (10^60) (by decide) Rat.le_refl)
    obtain ⟨Q⟩ := near_queue A U.giantNames_nodup (small_others U large) room
    exact M.realize Q J q.wpos

end Paper
end BHPT.SmallCore.Regular
