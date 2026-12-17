module
public import BHPT.SmallCoreNonTinyArcs

@[expose] public section

/-! The actual exceptional arcs are subsets of their mask-detected
outgoing tips and fit every owner's incoming expansion budget.
Each inequality uses the same deterministic ordinary weight table. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs
open MaskCoins.Wide
variable {b m : Nat}

def conflict (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat) (x y : Fin b) : Rat :=
  rowMass (List.finRange m) (fun i => if y∈S i then w x i else 0)

noncomputable def exceptionalIncoming (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (y : Fin b) : List (Fin b) :=
  (incoming H y).filter (fun x => decide ((1:Rat)/10≤conflict S w x y))

noncomputable def exceptionalOutgoing (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (x : Fin b) : List (Fin b) := by
  classical
  exact (List.finRange b).filter (fun y => decide (x∈exceptionalIncoming H S w y))

theorem exceptional_incoming_iff (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (x y : Fin b) :
    x∈exceptionalIncoming H S w y↔x∈incoming H y ∧ (1:Rat)/10≤conflict S w x y := by
  simp [exceptionalIncoming]

theorem exceptional_outgoing_iff (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (x y : Fin b) :
    y∈exceptionalOutgoing H S w x↔x∈exceptionalIncoming H S w y := by
  classical
  simp [exceptionalOutgoing,List.mem_finRange]

theorem conflict_under_global_mask (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (mask : Fin m→Fin b→Bool) (x y : Fin b)
    (nonneg : ∀ i,0≤w x i) (sound : ∀ i,y∈S i→w x i≠0→mask i y=true) :
    conflict S w x y≤rowMass ((List.finRange m).filter (fun i => mask i y)) (w x) := by
  unfold conflict
  rw [rowMass_filter]
  apply rowMass_le
  intro i _
  by_cases h : y∈S i
  · by_cases z : w x i=0
    · simp [z]
    · simp [h,sound i h z]
  · cases mask i y <;> simp [h,nonneg i]

theorem exceptional_outgoing_capacity (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (mask : Fin m→Fin b→Bool) (x : Fin b) (τ t : Rat)
    (τ0 : 0<τ) (τSmall : τ≤(1:Rat)/1000) (space : 2*(b:Rat)≤t)
    (bounds : ∀ i,0≤w x i ∧ w x i≤τ) (sum : rowMass (List.finRange m) (w x)≤(11:Rat)/10)
    (sound : ∀ i y,y∈S i→w x i≠0→mask i y=true)
    (over : ∀ D : List (Fin m),D.Nodup→D.length=Moments.rank τ→
      commonCount D mask≤2*(b:Rat)*sigma^Moments.rank τ) :
    ((exceptionalOutgoing H S w x).length:Rat)≤τ*t := by
  let X := exceptionalOutgoing H S w x
  let Y := Moments.exceptional (List.finRange m) mask (w x)
  have sub : X⊆Y := by
    intro y ym
    have v := (exceptional_incoming_iff H S w x y).mp ((exceptional_outgoing_iff H S w x y).mp ym)
    have a := conflict_under_global_mask S w mask x y (fun i => (bounds i).1) (fun i => sound i y)
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (Rat.le_trans v.2 a)⟩
  have xd : X.Nodup := (List.nodup_finRange _).filter _
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (xd.length_le_of_subset sub))
    (Moments.exceptional_has_supply _ (List.nodup_finRange _) mask _ τ t τ0 τSmall space
      (fun i _ => bounds i) sum over)

theorem exceptional_incoming_capacity (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (y : Fin b)
    (nonneg : ∀ x i,0≤w x i) (sum : ∀ i,rowMass (List.finRange b) (fun x => w x i)≤(11:Rat)/10) :
    (exceptionalIncoming H S w y).length≤11*((List.finRange m).filter (fun i => decide (y∈S i))).length := by
  let X := exceptionalIncoming H S w y
  let I := (List.finRange m).filter (fun i => decide (y∈S i))
  have h := rowMass_le X (fun _ => (1:Rat)/10) (fun x => conflict S w x y) (fun x xm =>
    ((exceptional_incoming_iff H S w x y).mp xm).2)
  rw [rowMass_const] at h
  have one (x : Fin b) : conflict S w x y=rowMass I (fun i => w x i) := by
    unfold conflict I
    rw [rowMass_filter]
    simp only [decide_eq_true_eq]
  rw [rowMass_congr X _ _ (fun x _ => one x),MaskGram.rowMass_swap] at h
  have each (i : Fin m) : rowMass X (fun x => w x i)≤(11:Rat)/10 := by
    let K := (List.finRange b).filter (fun x => decide (x∈X))
    have nd : X.Nodup := (incoming_nodup H y).filter _
    have p : K.Perm X := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr (by intro x; simp)
    rw [←rowMass_perm p,rowMass_filter]
    apply Rat.le_trans _ (sum i)
    apply rowMass_le
    intro x _
    by_cases xm : x∈X <;> simp [xm,nonneg x i]
  have e := rowMass_le I _ (fun _ => (11:Rat)/10) (fun i _ => each i)
  rw [rowMass_const] at e
  have aim : (X.length:Rat)≤((11*I.length:Nat):Rat) := by push_cast; grind
  exact Rat.natCast_le_natCast.mp aim

theorem incoming_owner_budget (R U b q : Nat) (big : 1000000≤R)
    (page : q≤b) (micro : 1000*R^100*U≤q) :
    11*(PaperPressure.K R*U)≤b/10000000000 := by
  have p := Nat.pow_le_pow_right (show 1≤R by omega) (show 12≤100 by decide)
  have bound : 110000000≤R^2 := Nat.le_trans (by decide : 110000000≤1000000^2)
    (Nat.pow_le_pow_left big _)
  have last : 10000000000*11*R^10≤1000*R^100 := by
    have h := Nat.mul_le_mul_right (R^10) bound
    rw [←Nat.pow_add] at h
    have j := Nat.mul_le_mul_left 1000 (Nat.le_trans h p)
    rw [←Nat.mul_assoc] at j
    exact j
  have charge := Nat.mul_le_mul_right U last
  have sum := Nat.le_trans (Nat.le_trans charge micro) page
  apply (Nat.le_div_iff_mul_le (by decide : 0<10000000000)).mpr
  unfold PaperPressure.K
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sum

end BHPT.SmallCore.BlockEligibility.Internal
