module
public import BHPT.AtomBulkFinishNative

@[expose] public section

/-! # Static tuple exclusions and the native lower stock

A deterministic mask may exclude the labels in a small list at each
slot *given every suffix*. The forbidden list can depend on all those
labels: both collisions and pair-distance exclusions are covered.
No independence of these exclusions is used, and the actual support
may still impose arbitrary later bans charged by the native ledger.
-/

namespace BHPT.AtomPrep
open Binary Coins Nibble
variable {v g j c K B d : Nat}

abbrev BulkForbid (v : Nat) := Trace v → List (Fin v)

def bulkClear (W : BulkForbid v) : Trace v→Bool
  | [] => true
  | x::X => decide (x∉W X) && bulkClear W X

def bulkBad (W : BulkForbid v) (d : Nat) : List (Trace v) :=
  (labelTuples v d).filter (fun X => !(bulkClear W X))

theorem bulk_bad_count (W : BulkForbid v)
    (cap : ∀ X : Trace v,X.length < d → (W X).length≤B) :
    (bulkBad W d).length≤d*B*v^(d-1) := by
  induction d with
  | zero => simp [bulkBad,labelTuples,bulkClear]
  | succ d ih =>
    let U := (labelTuples v d).flatMap (fun X => (W X).map (fun x => x::X))
    let V := (bulkBad W d).flatMap (fun X => (List.finRange v).map (fun x => x::X))
    have sub : bulkBad W (d+1)⊆U++V := by
      intro X hx
      obtain ⟨hx,hfail⟩ := List.mem_filter.mp hx
      have m := label_tuple_length hx
      cases X with
      | nil => cases m
      | cons x X =>
        have len := Nat.succ.inj m
        have inX : X∈labelTuples v d := len ▸ label_tuple_complete X
        by_cases h : x∈W X
        · exact List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨X,inX,List.mem_map.mpr ⟨x,h,rfl⟩⟩)
        · have b : X∈bulkBad W d :=
            List.mem_filter.mpr ⟨inX,by simpa [bulkClear,h] using hfail⟩
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨X,b,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩)
    have le := List.Nodup.length_le_of_subset
      ((label_tuples_distinct v (d+1)).filter _) sub
    have u : U.length≤(labelTuples v d).length*B := by
      apply flatMap_length_bound
      intro X hx
      rw [List.length_map]
      exact cap X (Nat.lt_succ_of_le (Nat.le_of_eq (label_tuple_length hx)))
    rw [label_tuple_count] at u
    have z : V.length≤(bulkBad W d).length*v := by
      apply flatMap_length_bound
      intro X _
      rw [List.length_map,List.length_finRange]
      exact Nat.le_refl _
    have t := Nat.le_trans z (Nat.mul_le_mul_right v
      (ih (fun X h => cap X (Nat.lt_succ_of_lt h))))
    have shift : d*B*v^(d-1)*v = d*B*v^d := by
      cases d with
      | zero => simp
      | succ d => rw [Nat.succ_sub_one,Nat.mul_assoc,←Nat.pow_succ]
    rw [shift] at t
    rw [List.length_append] at le
    rw [Nat.succ_sub_one,Nat.succ_mul,Nat.add_mul]
    rw [Nat.mul_comm (v^d)] at u
    rw [Nat.add_comm (d*B*v^d) (B*v^d)]
    exact Nat.le_trans le (Nat.add_le_add u t)

theorem bulk_clear_fresh (W : BulkForbid v) (pins : Fin d→Fin v)
    (body : ∀ X : Trace v, X⊆W X) (boundary : ∀ X i, pins i ∈ W X)
    (X : Trace v) (ok : bulkClear W X=true) : X.Nodup ∧ ∀ i,pins i∉X := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [bulkClear,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨nd,free⟩ := ih ok.2
    refine ⟨List.nodup_cons.mpr ⟨fun h => ok.1 (body X h),nd⟩,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with e|m
    · exact ok.1 (e ▸ boundary X i)
    · exact free i m

/-- Include exact collisions and the fixed boundary along with an
arbitrary extra list of exclusions, e.g. the union of all near balls. -/
def bulkFence (pins : Fin d→Fin v) (other : BulkForbid v) : BulkForbid v :=
  fun X => X ++ (List.finRange d).map pins ++ other X

theorem bulk_fence_width {pins : Fin d→Fin v} {other : BulkForbid v}
    (width : ∀ X : Trace v,X.length<K→(other X).length≤B) :
    ∀ X : Trace v,X.length<K→(bulkFence pins other X).length≤K+d+B := by
  intro X hX
  simp only [bulkFence,List.length_append,List.length_map,List.length_finRange]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.le_of_lt hX) d) (width X hX)

namespace PinMerge
variable {S : AtomTemplate v g} {P : BulkPaint v g c}

/-- The earlier assignments need only be injective within the actual
boundary. The raw comparison does not assert that the entire auxiliary
history is collision-free. -/
theorem provisional_of_clear (S : AtomTemplate v g) (extra : BulkForbid v)
    (anchors : ∀ i k,S.anchor i=S.anchor k→i=k)
    {X : Trace v} (len : X.length=S.free)
    (clear : bulkClear (bulkFence S.anchor extra) X=true) :
    (tupleRealization (beforeActivation S) X).isSome=true := by
  obtain ⟨nd,fr⟩ := bulk_clear_fresh (bulkFence S.anchor extra) S.anchor
    (fun _ _ m => List.mem_append_left _ (List.mem_append_left _ m))
    (fun _ i => List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))) X clear
  let U := beforeActivation S
  let h : X.length=U.free := len
  have inj : ∀ a b,tuplePlacement U X h a=tuplePlacement U X h b→a=b := by
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro i b
      refine Fin.addCases ?_ ?_ b
      · intro k e
        rw [tuple_placement_on_slot,tuple_placement_on_slot] at e
        exact congrArg (Fin.castAdd U.fixed) (Fin.ext (nd.getElem_inj.mp e))
      · intro k e
        rw [tuple_placement_on_slot,tuple_placement_on_anchor] at e
        exact False.elim (fr k (e ▸ List.getElem_mem _))
    · intro i b
      refine Fin.addCases ?_ ?_ b
      · intro k e
        rw [tuple_placement_on_anchor,tuple_placement_on_slot] at e
        exact False.elim (fr i (e.symm ▸ List.getElem_mem _))
      · intro k e
        rw [tuple_placement_on_anchor,tuple_placement_on_anchor] at e
        exact congrArg (Fin.natAdd U.free) (anchors i k e)
  unfold tupleRealization
  rw [dite_eq_left h]
  dsimp only
  rw [dite_eq_left inj]
  split
  · rfl
  · rename_i bad
    exact False.elim (bad ⟨fun _ => rfl,fun _ _ => rfl⟩)

theorem BulkMenu.mask_count (J : BulkMenu S P) (extra : BulkForbid v)
    (anchors : ∀ i k,S.anchor i=S.anchor k→i=k)
    (width : ∀ X : Trace v,X.length<S.free→(extra X).length≤B)
    (mask : ∀ X : Trace v,X.length=S.free→
      bulkClear (bulkFence S.anchor extra) X=true→J.mask X=true) :
    J.rejects.length ≤ S.free*(S.free+S.fixed+B)*v^(S.free-1) := by
  let W := bulkFence S.anchor extra
  have bad : J.rejects⊆bulkBad W S.free := by
    intro X hx
    obtain ⟨t,b⟩ := List.mem_filter.mp hx
    have len := label_tuple_length t
    refine List.mem_filter.mpr ⟨t,?_⟩
    cases ok : bulkClear W X with
    | false => rfl
    | true =>
      have ok' : J.legal X=true := by
        simp only [BulkMenu.legal,provisionalLegal,Bool.and_eq_true]
        exact ⟨provisional_of_clear S extra anchors len ok,mask X len ok⟩
      simp [ok'] at b
  apply Nat.le_trans (List.Nodup.length_le_of_subset
      ((label_tuples_distinct v S.free).filter _) bad)
  exact bulk_bad_count W (bulk_fence_width width)


/-- Explicit multiplier for the sparse-exclusion bound. In particular
a later global cutoff needs only show that this number times its
geometric ball size is at most the order. -/
def bulkFenceMultiplier (K : Nat) (M ε : Rat) : Nat :=
  1+(((K:Rat)*M)/ε).ceil.toNat

theorem bulk_fence_scaled {r w : Nat} (M ε b : Rat) (v0 : 0<v)
    (ε0 : 0<ε) (b0 : 0≤b) (d0 : 0<d) (rank : d≤K)
    (number : r≤d*w*v^(d-1)) (point : ((v^d:Nat):Rat)*b≤M)
    (room : bulkFenceMultiplier K M ε*w≤v) : (r:Rat)*b≤ε := by
  let q := bulkFenceMultiplier K M ε
  have scale : ((K:Rat)*M)/ε ≤ (q:Rat) := by
    have a := Rat.le_ceil (x := (K:Rat)*M/ε)
    have b' : ((K:Rat)*M/ε).ceil ≤ (q:Int) := by
      unfold q bulkFenceMultiplier
      omega
    exact Rat.le_trans a (by rw [←Rat.intCast_natCast q,Rat.intCast_le_intCast]; exact b')
  have km : (K:Rat)*M≤(q:Rat)*ε := by
    have u := Rat.mul_le_mul_of_nonneg_right scale (Rat.le_of_lt ε0)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt ε0)] at u
  have a := Nat.mul_le_mul_right (v^(d-1)) (Nat.mul_le_mul_right w rank)
  have h : r*v ≤ K*w*v^d := by
    have e := Nat.mul_le_mul_right v (Nat.le_trans number a)
    rwa [Nat.mul_assoc (K*w),←Nat.pow_succ,show (d-1).succ=d by omega] at e
  have amount := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) b0
  have factor := Rat.mul_le_mul_of_nonneg_left point (Rat.natCast_nonneg (a := K*w))
  rw [Rat.natCast_mul,Rat.natCast_mul (K*w),Rat.mul_assoc ((K*w:Nat):Rat)] at amount
  have h' := Rat.le_trans amount factor
  rw [Rat.natCast_mul] at h'
  have km' := Rat.mul_le_mul_of_nonneg_right km (Rat.natCast_nonneg (a := w))
  have lo := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr room) (Rat.le_of_lt ε0)
  change ((q*w:Nat):Rat)*ε ≤ (v:Rat)*ε at lo
  rw [Rat.natCast_mul] at lo
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
  grind

private theorem progressive {r : Rat} (u : 1≤r) {n m : Nat} (h : n≤m) :
    r^n ≤ r^m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    have a := Rat.mul_le_mul_of_nonneg_left u (Rat.pow_nonneg (n := m) (show 0≤r by grind))
    rw [Rat.mul_one,←Rat.pow_succ] at a
    exact Rat.le_trans ih a

private theorem diminishing {r : Rat} (r0 : 0≤r) (r1 : r≤1) {n m : Nat} (h : n≤m) :
    r^m ≤ r^n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    have a := Rat.mul_le_mul_of_nonneg_left r1 (Rat.pow_nonneg (n := m) r0)
    rw [Rat.mul_one,←Rat.pow_succ] at a
    exact Rat.le_trans a ih

private theorem power_mono {r a : Rat} (r0 : 0≤r) (le : r≤a) (n : Nat) : r^n ≤ a^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih r0)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans r0 le)))

/-- The matching constant depends on K but not on the host order.
This is not used for the one- and two-position exceptional-role costs. -/
def bulkPointConstant (K : Nat) (M ρ : Rat) : Rat := M/ρ^(2*K+1)

theorem BulkMenu.cut_cap (J : BulkMenu S P) (M ρ : Rat)
    (rank : S.free≤K)
    (prior : ((v^S.free:Nat):Rat)*J.ideal.cap≤M)
    (ρ0 : 0<ρ) (ρ1 : ρ≤1) (floor : ρ≤J.rate) :
    ((v^S.free:Nat):Rat)*J.range≤bulkPointConstant K M ρ := by
  have r := S.edgeBound
  have lo : ρ^(2*K+1)≤J.minProduct := Rat.le_trans
    (diminishing (Rat.le_of_lt ρ0) ρ1
      (show S.free+S.graph.edges.length≤2*K+1 by omega))
    (power_mono (Rat.le_of_lt ρ0) floor _)
  have cmp := div_le_of_denominator
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := v^S.free)) J.ideal.cap0) (Rat.pow_pos ρ0) lo
  have next := Rat.mul_le_mul_of_nonneg_right prior
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := 2*K+1) ρ0)))
  unfold range
  rw [Rat.div_def,←Rat.mul_assoc]
  exact Rat.le_trans cmp next

theorem step_cap_at_rank (A : List (RevealStep v p)) (p0 : 0≤p)
    (α : Rat) (α1 : 1≤α) (scaled : (v:Rat)*p≤α) (rank : A.length≤K) :
    ((v^A.length:Nat):Rat)*(BulkPrior.ofSteps A p0).cap ≤ α^K :=
  Rat.le_trans (BulkPrior.ofSteps_cap A p0 α scaled) (progressive α1 rank)

variable {F : Fin j→AtomTemplate v g} (st : BulkStatus v g) (σ : BulkTape v g c)

/-- The three inputs with actual geometric content: for each suffix
only B further exclusions; all collisions and excluded addresses are
covered by the fence; actual sampled colors imply availability. -/
theorem coupon_of_fences (A : BulkProgram F P) (extra : Fin j→BulkForbid v)
    (M μ ρ ε δ : Rat) (ε0 : 0<ε) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (rank : ∀ a,(F a).free≤K) (fixed : ∀ a,(F a).fixed≤2)
    (prior : ∀ a,((v^(F a).free:Nat):Rat)*(A.menu a).ideal.cap≤M)
    (floor : ∀ a,ρ≤(A.menu a).rate)
    (anchors : ∀ a i k,(F a).anchor i=(F a).anchor k→i=k)
    (width : ∀ a (X : Trace v), X.length<(F a).free→(extra a X).length≤B)
    (mask : ∀ a (X : Trace v), X.length=(F a).free→bulkClear (bulkFence (F a).anchor (extra a)) X=true→
      (A.menu a).mask X=true)
    (slots : ∀ a x y,P.color st σ (guestSlotPort (F a).guest y)=some ((A.menu a).slot x)→
      (F a).slotOK y=true)
    (edges : ∀ a i,i∈(F a).graph.edges→∀ e,
      P.color st σ (physicalPort e)=some ((A.menu a).edge i)→(F a).edgeOK e=true)
    (room : bulkFenceMultiplier K M ε*(K+2+B)≤v)
    (slack : μ+δ+ε≤1)
    (hit : ∀ a, Box (scoreOf ((A.menu a).forecast.colorRows P.stock st) σ -
      (A.menu a).predicted) δ) :
    RawCoupon st σ A (bulkPointConstant K M ρ) μ δ := by
  refine ⟨fun a => (A.menu a).cut_cap M ρ (rank a) (prior a) ρ0 ρ1 (floor a),hit,?_⟩
  intro a
  have n := (A.menu a).mask_count (extra a) (anchors a) (width a) (mask a)
  have h := Nat.le_trans (Nat.mul_le_mul_left (bulkFenceMultiplier K M ε)
    (Nat.add_le_add_right (Nat.add_le_add (rank a) (fixed a)) B)) room
  have l := bulk_fence_scaled M ε (A.menu a).ideal.cap
    (A.menu a).order ε0 (A.menu a).ideal.cap0 (A.menu a).positive (rank a) n (prior a) h
  rw [(A.menu a).no_erasure st σ (slots a) (edges a),Rat.add_zero]
  exact Rat.le_trans (Rat.add_le_add_left.mpr l) slack

end PinMerge
end BHPT.AtomPrep
