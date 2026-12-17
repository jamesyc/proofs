module
public import BHPT.PathCSevenPhysical
public import BHPT.PathCChronologicalEdits

@[expose] public section

/-! All inputs refer to the original J2 census and one physical C
sweep. These two results are on the same exact EBook from that sweep,
ready for D deletion and E word repair, not on new sampled rows. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem launch_frozen (U : LaunchDeck L S j q g n t)
    (live : Live L S.remainder) (isJ2 : Fin m→Bool) {j7 h s : Nat}
    (size : ∀ i, (rawSeven I i).length = if isJ2 i then 2*j7 else 0)
    (rowCap : ∀ i, (S.bills.filter (fun p=>rowSeven i (S.labels.owner p.job))).length ≤ h)
    (survive : 0<j7 ∧ h<j7)
    (hostCap : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤s)
    {ξ : Rat} (Q : GuestScale) (qj : Q.jobs=(j7:Rat))
    (rawMasks : ∀ x y : V, x≠y → x≠L.special → y≠L.special →
      Near (((List.finRange m).countP (fun i=> (U.raw i x && U.raw i y) && isJ2 i)):Rat) Q.Y ξ)
    (rawEnds : ∀ x y : V, x≠y → x≠L.special → y≠L.special →
      Near (((List.finRange m).countP (fun i=> decide (x∈rawSeven I i) && U.raw i y)):Rat) Q.Z ξ)
    (jobsPrice : (h:Rat)≤Q.jobErr)
    (maskPrice : ((s+s:Nat):Rat)+ξ≤Q.maskErr)
    (endPrice : ((s+s:Nat):Rat)+ξ≤Q.endErr) : FrozenMasks U.seven Q := by
  apply seven_frozen U.seven live U.raw (rawSeven I) (goneSeven S) isJ2
    (sweep_pin_invoice U) size (fun i=>goneSeven_row S i h (rowCap i)) (by omega)
    (fun x x0=>Nat.le_trans (S.column_edits U.raw x x0) (hostCap x x0))
    (fun x x0=>Nat.le_trans (goneSeven_column S x) (hostCap x x0))
    Q qj rawMasks rawEnds _ maskPrice endPrice
  have hq : ((2*h:Nat):Rat)/2=(h:Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_comm,Rat.mul_div_cancel (by decide : (2:Rat)≠0)]
  exact hq ▸ jobsPrice

theorem launch_old_count (U : LaunchDeck L S j q g n t)
    {A : List V} {T : Graph (hostOrder b)} {R : List (V → Bool)}
    {d ξ z u aerr : Rat} {r s h : Nat}
    (P : Panel A L T S.remainder R d ξ z r)
    (all : Supported A L.special T R d ξ s full 1)
    (raw : ∀ i, jobsAt U.seven i ≠ [] →
      U.raw i∈R ∧ Marginal A L.special T d ξ (U.raw i) u)
    (interior : ∀ i, 1+(Interior.guest S.bills i).length≤s)
    (rowCap : ∀ i, (S.bills.filter (fun p=>rowSeven i (S.labels.owner p.job))).length ≤ h)
    (endActive : ∀ i, U.seven.start i ≠ L.special ∧ U.seven.stop i ≠ L.special)
    (rawAdj : ∀ i x, jobsAt U.seven i ≠ [] → x≠L.special → U.raw i x=true →
      Near ((rawSeven I i).countP (AdjBit T x):Rat) (d*((rawSeven I i).length:Rat)) ξ)
    (poolPrice : radius r s ξ z≤aerr) (anchorPrice : (r:Rat)+ξ+((2*h:Nat):Rat)≤aerr) :
    OldCount U.seven d (u*(b:Rat)) aerr := by
  exact seven_old_count U.seven P ⟨launchSide_left L,launchSide_right L⟩ all U.raw
    (rawSeven I) (goneSeven S)
    (fun i used=>⟨(raw i used).1,(raw i used).2,
      Nat.le_trans (S.row_edits U.raw U.rawClosed i) (interior i)⟩)
    (fun i _=>sweep_pin_invoice U i) (fun i _=>goneSeven_row S i h (rowCap i))
    (S.afterFree_special U.raw) endActive
    (fun i x f=>((S.afterFree_true U.raw i x).mp f).1) rawAdj poolPrice anchorPrice

end BHPT.PathCase.StageG.CPanel
