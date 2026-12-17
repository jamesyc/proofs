module
public import BHPT.PathCaseParityObserve

@[expose] public section

/-! Stage B uses the actual oriented incidence graph in the first
Hall step. Exceptional same-guest/parent pairs use only the trivial
cap V; all other terms use the measured overlap count. -/

namespace BHPT.PathCase.ParityHall
open Coins Nibble SmallCore

private theorem indicator_count {α : Type} (Y : List α) (f : α→Bool) :
    (Y.map (fun y => indicator (f y))).sum =
      ((Y.filter f).length:Rat) := by
  unfold indicator
  rw [←sum_filter_as_ite Y f (fun _ => (1:Rat)),rat_sum_const,Rat.mul_one]

theorem single_count (r : α→β→Prop) [DecidableRel r] (Y : List α) (b : β) :
    single r Y b=((Y.filter fun y => decide (r y b)).length:Rat) :=
  indicator_count Y _

theorem pair_count (r : α→β→Prop) [DecidableRel r] (Y : List α) (b c : β) :
    pair r Y b c=((Y.filter fun y => decide (r y b ∧ r y c)).length:Rat) := by
  unfold pair
  rw [List.map_congr_left (g := fun y => indicator (decide (r y b ∧ r y c)))]
  · exact indicator_count Y _
  · intro y _
    by_cases b0 : r y b <;> by_cases c0 : r y c <;>
      simp [incidence,indicator,b0,c0]

/-- Ordered cross terms are not conflated with same-ID exceptions. -/
theorem bound_second (r : α→β→Prop) [DecidableRel r] (Y : List α) (W : List β)
    (good : β→β→Bool) (B : Nat) (C : Rat) (C0 : 0≤C)
    (bad : ∀ a∈W,(W.filter fun b => !good a b).length≤B)
    (over : ∀ a∈W,∀ b∈W,good a b=true → pair r Y a b≤C) :
    (W.map fun a => (W.map (pair r Y a)).sum).sum ≤
      (W.length:Rat)*((W.length:Rat)*C+(B:Rat)*(Y.length:Rat)) := by
  refine Rat.le_trans (rat_sum_map_le W _ (fun _ => (W.length:Rat)*C+(B:Rat)*(Y.length:Rat)) ?_)
    (by rw [rat_sum_const]; exact Rat.le_refl)
  intro a ha
  let p := fun b => !good a b
  have each (b : β) (hb : b∈W) :
      pair r Y a b ≤ C + (if p b then (Y.length:Rat) else 0) := by
    cases q : good a b
    · have ub : pair r Y a b ≤ (Y.length:Rat) := by
        rw [pair_count]
        exact Rat.natCast_le_natCast.mpr (List.length_filter_le ..)
      change pair r Y a b ≤ C+(if !good a b then (Y.length:Rat) else 0)
      simp only [q,Bool.not_false,ite_true]
      exact Rat.le_trans ub (by grind)
    · change pair r Y a b ≤ C+(if !good a b then (Y.length:Rat) else 0)
      simpa only [q,Bool.not_true,Bool.false_eq_true,ite_false,Rat.add_zero] using over a ha b hb q
  refine Rat.le_trans (rat_sum_map_le W _ _ each) ?_
  rw [rat_sum_map_add,rat_sum_const,←sum_filter_as_ite,rat_sum_const]
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (bad a ha))
    (Rat.natCast_nonneg (a := Y.length))
  exact Rat.add_le_add_left.mpr u

end BHPT.PathCase.ParityHall

namespace BHPT.PathCase.LeafRoster
open SmallCore
variable {v g : Nat} (L : LeafRoster v g)

/-- Each same-parent/same-guest exception is counted at most twice,
and the union is bounded by the sum of two actual global loads. -/
theorem exception_count (a : Fin L.count) (W : List (Fin L.count)) (nd : W.Nodup) :
    (W.filter fun b => !decide (L.apart a b)).length ≤
        L.parentCount (L.parent a) + L.guestCount (L.guest a) := by
  let p (b : Fin L.count) := L.parent b == L.parent a
  let q (b : Fin L.count) := L.guest b == L.guest a
  have point (b : Fin L.count) : (!decide (L.apart a b))=(p b||q b) := by
    by_cases P : L.parent b=L.parent a <;> by_cases Q : L.guest b=L.guest a
    · simp [apart,p,q,P,Q]
    · simp [apart,p,q,P]
    · simp [apart,p,q,Q]
    · simp [apart,p,q,P,Q,Ne.symm P,Ne.symm Q]
  have filter_or (T : List (Fin L.count)) :
      (T.filter fun b => p b || q b).length≤(T.filter p).length+(T.filter q).length := by
    induction T with
    | nil => simp
    | cons b T ih =>
      cases hb : p b <;> cases hc : q b <;> simp [hb,hc] <;> omega
  rw [List.filter_congr (fun b _ => point b)]
  refine Nat.le_trans (filter_or W) (Nat.add_le_add ?_ ?_)
  · rw [parentCount,List.countP_eq_length_filter]
    have dp : (W.filter p).Nodup := nd.filter _
    exact dp.length_le_of_subset (fun b hb => List.mem_filter.mpr
      ⟨List.mem_finRange _,(List.mem_filter.mp hb).2⟩)
  · rw [guestCount,List.countP_eq_length_filter]
    have dq : (W.filter q).Nodup := nd.filter _
    exact dq.length_le_of_subset (fun b hb => List.mem_filter.mpr
      ⟨List.mem_finRange _,(List.mem_filter.mp hb).2⟩)

end BHPT.PathCase.LeafRoster

namespace BHPT.PathCase.ParityOrientation
open Coins Nibble SmallCore
variable {v g : Nat}
variable (L : LeafRoster v g) (H : Graph v)

/-- Move the normalized finite deviation back to counting units. -/
theorem widen (n a m : Nat) (z f : Rat) (n0 : 0<n)
    (h : Close z (shift n m a f)) :
    (m:Rat)*f-z*(n:Rat)≤(a:Rat) ∧
      (a:Rat)≤(m:Rat)*f+z*(n:Rat) := by
  have nn := Rat.natCast_pos.mpr n0
  have nz := Rat.ne_of_gt nn
  have e : shift n m a f*(n:Rat)=(a:Rat)-(m:Rat)*f := by
    unfold shift
    rw [←Rat.div_def,Rat.div_mul_cancel nz]
  have l := Rat.mul_lt_mul_of_pos_right h.1 nn
  have u := Rat.mul_lt_mul_of_pos_right h.2 nn
  rw [e,Rat.neg_mul] at l
  rw [e] at u
  constructor <;> grind

/-- Explicit numerical one-sided inequalities for the pre-orientation
lists. All four probability rows are from a single actual raw graph
and its trimmed masks. The two scalar inequalities are exactly those
needed to charge exceptional ordered pairs and close Cauchy--Schwarz. -/
structure Threshold (m eps z : Rat) (q PC GC : Nat) : Prop where
  positive : 0<m
  eps0 : 0≤eps
  eps1 : eps<1
  floor : 0<v
  enough : v≤L.count
  qsmall : q≤v
  parent : ∀ x, L.parentCount x≤PC
  guest : ∀ i, L.guestCount i≤GC
  inbound : ∀ x, (q:Rat)+z*(v:Rat)≤((heads L H x).length:Rat)*(1/2)
  single : ∀ a, (1-eps)*m*(v:Rat)+z*(v:Rat)≤((tips L H a).length:Rat)*(1/2)
  pair : ∀ a b, L.apart a b →
    ((joints L H a b).length:Rat)*((1/2:Rat)^2)+z*(v:Rat)≤(1+eps)*m*m*(v:Rat)
  errors : ((PC+GC:Nat):Rat)≤eps*m*m*((L.count-v:Nat):Rat)
  room : ((v-q:Nat):Rat)*(1+2*eps)<(1-eps)*(1-eps)*(v:Rat)

private theorem rat_dist_add (x a b : Rat) : x*(a+b)=x*a+x*b := Rat.mul_add _ _ _

theorem choose_targets_measured (m eps z : Rat) (q PC GC : Nat)
    (h : Threshold L H m eps z q PC GC) (PC0 : 0<PC) (ω : Edge v→Bool)
    (O : Observed L H z ω) : Nonempty (L.TargetSelection H ω) := by
  classical
  let Y := List.finRange v
  let r := L.permissible H ω
  have hc (x : Fin v) : q≤(Hall.neighbors r [x] (List.finRange L.count)).length := by
    apply Rat.natCast_le_natCast.mp
    have b := (widen _ _ _ _ _ h.floor (O.incoming x)).1
    have a := h.inbound x
    change (q:Rat)≤((Hall.neighbors r [x] (List.finRange L.count)).length:Rat)
    change _≤((Hall.neighbors r [x] (List.finRange L.count)).length:Rat) at b
    grind
  have r1 (a : Fin L.count) : (1-eps)*m*(v:Rat)≤ParityHall.single r Y a := by
    have e : (Y.filter fun x => decide (r x a)) = Hall.neighbors (fun a x => r x a) [a] Y := by
      simp [Hall.neighbors]
    rw [ParityHall.single_count,e]
    have b := (widen _ _ _ _ _ h.floor (O.single a)).1
    have a' := h.single a
    change _≤((Hall.neighbors (fun a x => r x a) [a] Y).length:Rat) at b
    grind
  have r2 (a b : Fin L.count) (g : L.apart a b) :
      ParityHall.pair r Y a b≤(1+eps)*m*m*(v:Rat) := by
    rw [ParityHall.pair_count]
    have e := (widen _ _ _ _ _ h.floor (O.overlap a b g)).2
    exact Rat.le_trans e (h.pair a b g)
  refine L.choose_all_targets H ω q h.enough hc ?_
  intro W Wd Wl
  let n : Rat := v
  let w : Rat := W.length
  let A : Rat := w*((1-eps)*m*n)
  let B : Rat := w*w*((1+2*eps)*m*m*n)
  have u : ((L.count-v:Nat):Rat)≤w := Rat.natCast_le_natCast.mpr Wl
  have n0 : 0<n := Rat.natCast_pos.mpr h.floor
  have w0 : 0≤w := Rat.natCast_nonneg
  have m0 : 0≤m := Rat.le_of_lt h.positive
  have epsa : 0≤1-eps := by grind [h.eps1]
  have epsb : 0≤1+2*eps := by
    have p := Rat.mul_nonneg (by decide : (0:Rat)≤2) h.eps0
    grind
  have epsm : 0≤eps*m*m := Rat.mul_nonneg (Rat.mul_nonneg h.eps0 m0) m0
  have e : ((PC+GC:Nat):Rat)≤eps*m*m*w :=
    Rat.le_trans h.errors (Rat.mul_le_mul_of_nonneg_left u epsm)
  have A0 : 0≤A :=
    Rat.mul_nonneg w0 (Rat.mul_nonneg (Rat.mul_nonneg epsa m0) (Rat.le_of_lt n0))
  have B0 : 0≤B :=
    Rat.mul_nonneg (Rat.mul_nonneg w0 w0) (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg epsb m0) m0) (Rat.le_of_lt n0))
  have first : A≤(W.map (ParityHall.single r Y)).sum := by
    change w*((1-eps)*m*n)≤_
    rw [←rat_sum_const W ((1-eps)*m*n)]
    exact rat_sum_map_le W (fun _ => (1-eps)*m*n) _ (fun a _ => r1 a)
  have C0 : 0≤(1+eps)*m*m*n := by
    have k : (0:Rat)≤1+eps := by grind [h.eps0]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg k m0) m0) (Rat.le_of_lt n0)
  have second := ParityHall.bound_second r Y W (fun a b => decide (L.apart a b)) (PC+GC)
    ((1+eps)*m*m*n) C0
    (fun a _ => Nat.le_trans (L.exception_count a W Wd) (Nat.add_le_add (h.parent _) (h.guest _)))
    (fun a _ b _ h => r2 a b (decide_eq_true_eq.mp h))
  have e2 := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt n0)
  have b' : (W.map fun a => (W.map (ParityHall.pair r Y a)).sum).sum≤B := by
    refine Rat.le_trans second (Rat.le_trans (b := w*(w*((1+eps)*m*m*n)+eps*m*m*w*n)) ?_ ?_)
    · have yl : Y.length=v := List.length_finRange
      rw [yl]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.mpr e2) w0
    · have dist : (1+2*eps)*m*m*n = (1+eps)*m*m*n+eps*m*m*n := by
        rw [show 1+2*eps=1+eps+eps by grind]
        rw [Rat.add_mul,Rat.add_mul,Rat.add_mul]
      dsimp [B]
      rw [dist]
      have e : w*(w*((1+eps)*m*m*n)+eps*m*m*w*n) =
          w*w*( (1+eps)*m*m*n ) + w*w*(eps*m*m*n) := by
        rw [Rat.mul_add]
        grind
      rw [e,Rat.mul_add]
      exact Rat.le_refl
  have wpos : 0<w := by
    apply Rat.lt_of_le_of_ne w0
    intro z
    have e0 : ((PC+GC:Nat):Rat)≤0 := by simpa only [←z,Rat.mul_zero] using e
    have epos : (0:Rat)<((PC+GC:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
    exact Rat.not_lt.mpr e0 epos
  have factor0 : 0<w*w*m*m*n :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos wpos wpos) h.positive) h.positive) n0
  have ab := Rat.mul_lt_mul_of_pos_right h.room factor0
  have ab' : ((v-q:Nat):Rat)*B<A*A := by
    dsimp [A,B]
    have eq1 : ((v-q:Nat):Rat)*(1+2*eps)*(w*w*m*m*n) =
        ((v-q:Nat):Rat)*(w*w*((1+2*eps)*m*m*n)) := by grind
    have eq2 : (1-eps)*(1-eps)*(v:Rat)*(w*w*m*m*n) =
        (w*((1-eps)*m*n))*(w*((1-eps)*m*n)) := by dsimp [n]; grind
    rwa [eq1,eq2] at ab
  have z := ParityHall.support_from_row_counts r Y W (List.nodup_finRange _) A B A0 B0 first b' (v-q) ab'
  change v-q < (Hall.neighbors (fun a x => L.permissible H ω x a) W (List.finRange v)).length at z
  have qv := h.qsmall
  omega

/-- Actual A-supply and numerical inequalities produce the full exact
B receipt, including genuine parity, current original edge and guest
slot usages, and the final degree discrepancy bound. -/
theorem pay_at_cutoff (K b : Nat) (m eps z : Rat) (q PC GC : Nat)
    (h : Threshold L H m eps z q PC GC)
    (z0 : 0<z) (big : sidesCutoff K 2 b z≤v) (roster : L.count≤b*v) (b0 : 0<b)
    (PC0 : 0<PC) (read : PC≤(AtomPrep.PinMerge.sampleScale v)^2)
    (testsize : v+L.count+L.count^2≤v^K)
    (P : List (Fin v × Fin v)) (Q Z : Nat)
    (mass : L.count<(Z+1)*Q) (leftLarge : v+4*(PC+GC)≤L.count)
    (rawPair : ∀ a b, L.apart a b →
      2*GC+2*(PC+Q+1)+Z<(L.jointCandidates H a b).length) :
    Nonempty (LeafRoster.BReceipt (L := L) (H := H) P PC Q) := by
  obtain ⟨ω,_,O⟩ := observe_real L H K b PC z z0 big roster b0 PC0 h.parent read testsize
  obtain ⟨S⟩ := choose_targets_measured L H m eps z q PC GC h PC0 ω O
  exact LeafRoster.pay_real_parity S P GC PC Q Z mass leftLarge h.guest h.parent rawPair

end BHPT.PathCase.ParityOrientation
