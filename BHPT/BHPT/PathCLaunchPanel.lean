module
public import BHPT.PathCLaunchLongCounts

@[expose] public section

/-! Bind the single frozen side draw to the actual graph left by the
same C sweep that supplies every mask and endpoint edit receipt. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge ConditionalBanks
variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem sweep_damage (S : Sweep I) {s : Nat}
    (hostCap : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤s) :
    Damage L.special I.residual S.remainder (2*s) := by
  apply damage_of_deletion (R:=S.edges)
  intro x ax
  exact Nat.le_trans (paid_incidence (Work.entries S.bills) x) (Nat.mul_le_mul_left 2 (hostCap x ax))

theorem launch_panel (S : Sweep I) {A : List V} {R : List (V→Bool)}
    {d ξ z : Rat} {s : Nat}
    (size : A.length=2*b) (bn : 1≤b) (width : 0≤ξ) (unit : 0≤d ∧ d≤1)
    (draw : Drawn A L I.residual R z)
    (hostCap : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤s) :
    Panel A L I.residual S.remainder R d ξ z (2*s) :=
  ⟨size,bn,width,unit,draw,sweep_damage S hostCap⟩

/-- Distinct original paid jobs imply distinct physical bills. In
particular the per-guest cap applies to the seven-edge subcatalogue. -/
theorem seven_count_le_guest (S : Sweep I) (i : Fin m) :
    (S.bills.filter (fun p=>rowSeven i (S.labels.owner p.job))).length ≤
      (S.bills.filter (fun p=>p.job.guest==i)).length := by
  have nd : S.bills.Nodup :=
    List.Pairwise.of_map Work.Bill.job (fun a b ne eq => ne (congrArg Work.Bill.job eq))
      (S.jobs.nodup_iff.mpr S.labels.once)
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro p h
  obtain ⟨hp,f⟩ := List.mem_filter.mp h
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp f).1
  exact List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr ((S.labels.row _ (S.listed hp)).trans eq)⟩

end BHPT.PathCase.StageG.CPanel
