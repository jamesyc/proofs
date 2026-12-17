module
public import BHPT.PathCLaunchMeasured

@[expose] public section

/-! Stage C.3 leaves J1 alone but C.1 may spend its odd path.
Carry the original J1 row tests through the physical C masks rather
than silently treating post-C rows as the original registered masks. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

private theorem injective_edits {α β : Type} {X : List α} {Y : List β}
    {e : α → β} (nd : (X.map e).Nodup) (covered : X.map e ⊆ Y) (f h : β→Bool) :
    edits X (fun i=>f (e i)) (fun i=>h (e i)) ≤ edits Y f h := by
  unfold edits
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  have v := List.Nodup.length_le_of_subset
    (nd.filter (fun i=>f i != h i))
    (l₂:=Y.filter (fun i=>f i != h i))
    (fun i hi=>List.mem_filter.mpr ⟨covered (List.mem_filter.mp hi).1,(List.mem_filter.mp hi).2⟩)
  rwa [List.filter_map,List.length_map] at v

theorem launch_long_pair (U : LaunchDeck L S j q g n t) (x y : V)
    (ax : x≠L.special) (ay : y≠L.special) {s : Nat}
    (hostCap : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤s)
    {center ξ : Rat}
    (pre : Near (((List.finRange g).countP (fun i=>U.raw (U.fOwner i) x &&
      U.raw (U.fOwner i) y)):Rat) center ξ) :
    Near ((goodRows U.long x y).length:Rat) center (((s+s:Nat):Rat)+ξ) := by
  have dn : ((List.finRange g).map U.fOwner).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun d e=>d (U.fOwnerInj e)))
  have col (x : V) (ax : x≠L.special) :
      edits (List.finRange g) (fun i=>U.raw (U.fOwner i) x) (fun i=>U.long.free i x) ≤ s :=
    Nat.le_trans (injective_edits (Y:=List.finRange m) dn (fun _ _=>List.mem_finRange _) (fun i=>U.raw i x)
      (fun i=>S.afterFree L U.raw i x))
      (Nat.le_trans (S.column_edits U.raw x ax) (hostCap x ax))
  have h := Nat.le_trans
    (both (List.finRange g) (fun i=>U.raw (U.fOwner i) x) (fun i=>U.long.free i x)
      (fun i=>U.raw (U.fOwner i) y) (fun i=>U.long.free i y))
    (Nat.add_le_add (col x ax) (col y ay))
  have p := (cost _ _ _ h).combine pre
  unfold goodRows
  rw [←List.countP_eq_length_filter]
  exact p

theorem launch_long_support (U : LaunchDeck L S j q g n t)
    {A : List V} {T : Graph (hostOrder b)} {R : List (V → Bool)}
    {d ξ z u Δ ΔD α τ : Rat} {r s k h l : Nat}
    (P : Panel A L T S.remainder R d ξ z r)
    (all : Supported A L.special T R d ξ s full 1)
    (pre : LongBase A L.special T (fun i=>U.raw (U.fOwner i)) u d ξ)
    (mem : ∀ i,U.raw (U.fOwner i)∈R)
    (interior : ∀ i,1+(Interior.guest S.bills (U.fOwner i)).length≤s)
    (hostCap : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤k)
    (bills : LongBudget b g h l u d (((k+k:Nat):Rat)+ξ) (radius r s ξ z) Δ ΔD α τ) :
    FSupport L S.remainder U.long (launchSide L) h l Δ ΔD α τ := by
  constructor
  · intro i k X nd len active
    have row : Supported A L.special T R d ξ s (U.long.free i) u :=
      ⟨_,mem i,pre.row i,Nat.le_trans (S.row_edits U.raw U.rawClosed _) (interior i)⟩
    have e := site_price P ⟨launchSide_left L,launchSide_right L⟩ all row
      (S.afterFree_special U.raw (U.fOwner i)) k X nd (by omega) (fun x hx eq=>active (eq ▸ hx))
    have low : u*(b:Rat)*d^X.length-radius r s ξ z ≤
        (onSide S.remainder (U.long.free i) (launchSide L) k X:Rat) := by
      have t := e.down; grind only
    apply Rat.le_trans (bills.reserve _ len)
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg bills.τ0)
    have monotone {a c : Rat} (e : a≤c) (v : Rat) : a-v ≤ c-v := by grind only
    exact monotone (Rat.mul_le_mul_of_nonneg_right low (Rat.pow_nonneg bills.α0)) _
  · intro x y ne ax ay
    have e := (launch_long_pair U x y ax ay hostCap (pre.pair x y ne ax ay)).down
    have low : u*u*(g:Rat)-(((k+k:Nat):Rat)+ξ) ≤ ((goodRows U.long x y).length:Rat) := by
      grind only
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact Rat.le_trans bills.common (Rat.mul_le_mul_of_nonneg_left low Rat.natCast_nonneg)

end BHPT.PathCase.StageG.CPanel
