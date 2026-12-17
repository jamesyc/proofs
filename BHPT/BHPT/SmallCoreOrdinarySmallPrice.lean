module
public import BHPT.SmallCoreOrdinaryDyadicCut
public import BHPT.SmallCoreOrdinaryProtectedPrice

@[expose] public section

/-! Complementary small-anchor case, with explicit rational price and
an integer dyadic cutoff. No protected class is needed in this case:
a single trace has no difficult ordinary rows at all. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun OrdinaryScalar

private theorem contact_bounded (A : List (Fin w)) (floor : Nat) (floorPos : 0<floor)
    (β s : Rat) (β0 : 0≤β) (s0 : 0≤s) (cap : (A.length:Rat)/(floor:Rat)≤β)
    (W : List Nat) (h : Nat) (top : ∀ b∈W,b≤h) (unit : (h:Rat)*s≤1/2) :
    contactPrice A floor (1+s) W≤(1+2*s*β)^W.sum := by
  induction W with
  | nil => simp [contactPrice]
  | cons b W ih =>
    let u := (b:Rat)*s
    let δ := (A.length:Rat)/(floor:Rat)
    have δ0 : 0≤δ :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr floorPos)))
    have u0 : 0≤u := RatBounds.nat_mul_nonneg b s0
    have uHalf : u≤1/2 :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (top b List.mem_cons_self)) s0) unit
    have upper := RatBounds.power_upper b s0 uHalf
    have lower := RatBounds.power_lower b s0
    have less := Rat.mul_le_mul_of_nonneg_left uHalf (Rat.mul_nonneg (by decide : (0:Rat)≤2) u0)
    have plain : (1+s)^b-1≤2*u := by grind
    have factor :=
      mul_pow_le plain cap (show 0≤(1+s)^b-1 by grind) δ0
    have factor' : 1+((1+s)^b-1)*δ≤(1+2*s*β)^b := by
      have rate : 0≤2*s*β := Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) β0
      have bound := RatBounds.power_lower b rate
      grind
    have positive : 0≤1+((1+s)^b-1)*δ := by
      have t := Rat.mul_nonneg (show 0≤(1+s)^b-1 by grind) δ0
      grind
    have rest := ih (fun x hx => top x (List.mem_cons_of_mem _ hx))
    have rest0 := contactPrice_nonneg A floor (1+s) floorPos (show 1≤1+s by grind) W
    change (1+((1+s)^b-1)*δ)*contactPrice A floor (1+s) W≤_
    rw [List.sum_cons,pow_sum _ (by
      have nn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) s0) β0
      grind)]
    exact mul_pow_le factor' rest positive rest0

private theorem small_contact_product (A : List (Fin w)) (floor : Nat) (floorPos : 0<floor)
    (K h : Nat) (K0 : 0<K) (h0 : 0<h)
    (β : Rat) (β0 : 0≤β) (beta : ((2*K : Nat):Rat)*β≤1/1000000000000)
    (cap : (A.length:Rat)/(floor:Rat)≤β) (W : List Nat) (top : ∀ b∈W,b≤h) :
    contactPrice A floor (1+((2*h : Nat):Rat)⁻¹) W ≤
      (1+((2*h : Nat):Rat)⁻¹)^(2*(W.sum/(1000000*K)+1)) := by
  let M := 1000000*K
  let O := W.sum/M+1
  let s := ((2*h : Nat):Rat)⁻¹
  let q := 1+s
  let u := 2*s*β
  have M0 : 0<M := Nat.mul_pos (by decide) K0
  have hpos : 0<((2*h : Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have s0 : 0<s := Rat.inv_pos.mpr hpos
  have scale : ((2*h : Nat):Rat)*s=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  have half : (h:Rat)*s=1/2 := by
    rw [Rat.natCast_mul] at scale
    grind
  have sHalf : s≤1/2 := by
    have h1 : (1:Rat)≤(h:Rat) := Rat.natCast_le_natCast.mpr h0
    have m := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt s0)
    rw [Rat.one_mul,half] at m
    exact m
  have u0 : 0≤u := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt s0)) β0
  have Msmall : (M:Rat)*u≤s := by
    have b := Rat.mul_le_mul_of_nonneg_left beta
      (Rat.mul_nonneg (by decide : (0:Rat)≤1000000) (Rat.le_of_lt s0))
    change (1000000*s)*(((2*K : Nat):Rat)*β)≤(1000000*s)*(1/1000000000000) at b
    have eq : (M:Rat)*u=(1000000*s)*(((2*K : Nat):Rat)*β) := by
      simp only [M,u,Rat.natCast_mul]
      grind
    rw [eq]
    grind
  have square := RatBounds.square_mono (RatBounds.nat_mul_nonneg M u0) Msmall
  have ups := RatBounds.power_upper M u0 (Rat.le_trans Msmall sHalf)
  have sqSmall := Rat.mul_le_mul_of_nonneg_left sHalf (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt s0))
  have q2 : (1+u)^M≤q^2 := by
    dsimp only [q]
    rw [show (2:Nat)=1+1 from rfl,Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind
  have productBound := contact_bounded A floor floorPos β s β0 (Rat.le_of_lt s0) cap W h top
    (show (h:Rat)*s≤1/2 by rw [half]; exact Rat.le_refl)
  have a := Nat.mod_add_div W.sum M
  have b := Nat.mod_lt W.sum M0
  have count : W.sum≤M*O := by
    dsimp only [O]
    rw [Nat.mul_succ]
    omega
  have qpos : 0<q := by dsimp [q]; grind
  have uPos : 0<1+u := by grind
  calc
    _ ≤ (1+u)^W.sum := productBound
    _ ≤ (1+u)^(M*O) := power_mono (by grind) count
    _ = ((1+u)^M)^O := pow_repeat _ (Rat.ne_of_gt uPos) _ _
    _ ≤ (q^2)^O := pow_le_base (Rat.pow_nonneg (Rat.le_of_lt uPos)) q2 _
    _ = _ := (pow_repeat _ (Rat.ne_of_gt qpos) _ _).symm

private theorem small_exponent_room (p K h S : Nat) (pBig : 10^16≤p)
    (K0 : 0<K) (hs : S≤2*K*p) :
    2*(S/(1000000*K)+1)+(2*h)*(p/(200*h))≤((p/25)/2+1) := by
  let M := 1000000*K
  let o := S/M
  let b := p/(200*h)
  have sb : o*M≤S := Nat.div_mul_le_self S M
  have rotate : o*M=(2*K)*(500000*o) := by
    change o*(1000000*K)=(2*K)*(500000*o)
    calc
      _ = o*((2*500000)*K) := rfl
      _ = _ := by ac_rfl
  rw [rotate] at sb
  have so := Nat.le_of_mul_le_mul_left (Nat.le_trans sb hs) (Nat.mul_pos (by decide) K0)
  have po : o≤p/500000 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm 500000 o ▸ so)
  have age : b*(200*h)≤p := Nat.div_mul_le_self p (200*h)
  have bond : b*(200*h)=((2*h)*b)*100 := by
    calc
      _ = b*((2*100)*h) := rfl
      _ = _ := by ac_rfl
  rw [bond] at age
  have last : (2*h)*b≤p/100 := (Nat.le_div_iff_mul_le (by decide)).mpr age
  change 2*(o+1)+(2*h)*b≤_
  omega

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

private theorem small_anchor_price (p : Nat) (large : 10^16≤p)
    (R : List (Edge w)) (len : R.length≤p) (forest : List (Fin G.order)) (fn : forest.Nodup)
    (miss : Fin w→List (Fin w)) (floor : Nat) (floorPos : 0<floor)
    (β : Rat) (β0 : 0≤β) (beta : ((2*K : Nat):Rat)*β≤1/1000000000000)
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (h : Nat) (h0 : 0<h) (K0 : 0<K) (small : h*h≤p)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤h)
    (same : R.length=r) :
    priceRoster S.slots forest miss R floor (1+((2*h : Nat):Rat)⁻¹) (p/25)≤1/2 := by
  let W := forest.map (contactCount G (vertices S.slots))
  let s := ((2*h : Nat):Rat)⁻¹
  let q := 1+s
  let m := 2*(W.sum/(1000000*K)+1)
  let k := (p/25)/2+1
  let b := p/(200*h)
  let D := (2:Rat)*(p:Rat)
  have P0 : 0<(p:Rat) := Rat.natCast_pos.mpr (by omega)
  have D0 : 0<D := Rat.mul_pos (by decide) P0
  have hpos : 0<((2*h : Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have s0 : 0<s := Rat.inv_pos.mpr hpos
  have one : 1≤q := by dsimp [q]; grind
  have q0 : 0<q := by grind
  have kpos : 0<q^k := Rat.pow_pos q0
  have stock := slot_contact_stock G S.induced forest fn
  change W.sum≤2*K*S.slots.length at stock
  have wr : W.sum≤2*K*p :=
    Nat.le_trans stock (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq S.size) (same ▸ len)))
  have room : m+(2*h)*b≤k := small_exponent_room p K h W.sum large K0 wr
  have oneBlock : 2≤q^(2*h) := by
    have sb : ((2*h : Nat):Rat)*s=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
    have base := RatBounds.power_lower (2*h) (Rat.le_of_lt s0)
    rw [sb,show (1:Rat)+1=2 by decide +kernel] at base
    exact base
  have guard : 4*p≤2^b := ordinary_small_dyadic_guard p h large h0 small
  have cast := Rat.natCast_le_natCast.mpr guard
  rw [Rat.natCast_mul,Rat.natCast_pow] at cast
  change (4:Rat)*(p:Rat)≤(2:Rat)^b at cast
  have growth : q^m*((4:Rat)*(p:Rat))≤q^k := by
    calc
      _ ≤ q^m*((2:Rat)^b) := Rat.mul_le_mul_of_nonneg_left cast (Rat.pow_nonneg (Rat.le_of_lt q0))
      _ ≤ q^m*((q^(2*h))^b) := Rat.mul_le_mul_of_nonneg_left
        (pow_le_base (by decide) oneBlock b) (Rat.pow_nonneg (Rat.le_of_lt q0))
      _ = q^(m+(2*h)*b) := by rw [pow_sum q (Rat.ne_of_gt q0) m ((2*h)*b),pow_repeat q (Rat.ne_of_gt q0) (2*h) b]
      _ ≤ _ := power_mono one room
  have weight : ∀ b∈W,b≤h := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact top x hx
  have each (e : Edge w) (he : e∈R) :
      twoPrice (miss e.low) (miss e.high) floor q W (p/25)≤D⁻¹ := by
    have left := small_contact_product (miss e.low) floor floorPos K h K0 h0 β β0 beta
      (hit _ (mem_vertices.mpr ⟨e,he,.inl rfl⟩)) W weight
    have right := small_contact_product (miss e.high) floor floorPos K h K0 h0 β β0 beta
      (hit _ (mem_vertices.mpr ⟨e,he,.inr rfl⟩)) W weight
    have bill := Rat.le_trans (Rat.add_le_add_right.mpr left) (Rat.add_le_add_left.mpr right)
    have u := Rat.mul_le_mul_of_nonneg_left bill (Rat.le_of_lt (Rat.inv_pos.mpr kpos))
    apply Rat.le_trans u
    have priced : q^m+q^m≤(q^k)*D⁻¹ := by
      apply Rat.le_of_mul_le_mul_left (c := D) _ D0
      have cancel : D*((q^k)*D⁻¹)=q^k := by
        have eq : D*((q^k)*D⁻¹)=(q^k)*(D*D⁻¹) := by grind
        rw [eq,Rat.mul_inv_cancel _ (Rat.ne_of_gt D0),Rat.mul_one]
      have lhs : D*(q^m+q^m)=q^m*(4*(p:Rat)) := by dsimp [D]; grind
      rw [lhs,cancel]
      exact growth
    change (q^k)⁻¹*(q^m+q^m)≤D⁻¹
    exact Rat.le_of_mul_le_mul_left (c := q^k)
      (by rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt kpos),Rat.one_mul]; exact priced) kpos
  have total := sum_bound_rat R _ _ each
  have budget := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len)
    (Rat.le_of_lt (Rat.inv_pos.mpr D0))
  have half : (p:Rat)*D⁻¹≤(1:Rat)/2 := by
    apply Rat.le_of_mul_le_mul_left (c:=D) _ D0
    have eq : D*((p:Rat)*D⁻¹)=(p:Rat)*(D*D⁻¹) := by grind
    rw [eq,Rat.mul_inv_cancel _ (Rat.ne_of_gt D0),Rat.mul_one]
    dsimp only [D]
    grind
  exact Rat.le_trans total (Rat.le_trans budget half)

/-- Complete the small-anchor branch using one actually legal
placement with zero difficult row edges. -/
theorem select_small_anchor_dyadic {H : Graph w} (p : Nat) (pBig : 10^16≤p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β)
    (j : Nat) (cap : (2*K)*j≤p/25)

    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (K0 : 0<K) (h : Nat) (h0 : 0<h) (small : h*h≤p)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤h)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  let q : Rat := 1+((2*h : Nat):Rat)⁻¹
  let d := p/25
  let bad (e : Edge w) (tr : List (Fin w)) := decide (d<twoHits forest S.slots miss tr e)
  have one : 1≤q := by
    have p : 0<((2*h : Nat):Rat) := Rat.natCast_pos.mpr (by omega)
    have i := Rat.le_of_lt (Rat.inv_pos.mpr p)
    dsimp only [q]; grind
  have len : R.length≤p := Nat.le_trans (Nat.le_of_eq same) rp
  have charged := S.small_anchor_price p pBig R len forest fn miss floor floorPos β β0 budget
    hit h h0 K0 small top same
  have pay := expected_row_failures S.slots forest miss R run floor floorPos enough q one d
  have lt : (R.map (fun e => run.mean (fun tr => Coins.indicator (bad e tr)))).sum<1 := by
    have both := Rat.le_trans pay charged
    change (R.map (fun e => run.mean (fun tr => Coins.indicator (bad e tr)))).sum≤1/2 at both
    grind
  obtain ⟨tr,live,all⟩ := exists_no_bad run R bad lt
  refine ⟨tr,live,fun A => ?_⟩
  refine S.from_actual_contacts A.place R [] same rn (by simp) (by simp)
    matching available A.hostApart ⟨0,G.nonempty⟩ forest fn A.noOtherMiss j d A.localCap cap
    (.inr (by dsimp [d]; omega)) (by simp) ?_
  intro e he _
  have good := of_decide_eq_false (all e he)
  rw [A.exact_hits S S.slots e he]
  exact Nat.le_of_not_gt good


theorem small_anchor_dyadic {H : Graph w} (p : Nat) (pBig : 10^16≤p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β)
    (j : Nat) (cap : (2*K)*j≤p/25)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (K0 : 0<K) (h : Nat) (h0 : 0<h) (small : h*h≤p)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤h)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_small_anchor_dyadic p pBig rp large R same rn matching available
    forest fn miss run floor floorPos enough β β0 j cap hit K0 h h0 small top budget) real

end OrdinarySlots
end BHPT.SmallCore
