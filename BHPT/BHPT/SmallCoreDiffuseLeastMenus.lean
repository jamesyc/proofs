module
public import BHPT.SmallCoreDiffuseLeastScale

@[expose] public section

/-! The real masks and the menu losses on every accepted visit suffice
for all the prefix witness tests simultaneously. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
namespace Bench
variable (W : Bench C T R d)

include W in
theorem enough : 462≤b := by have h := W.stock.large; omega

noncomputable abbrev layoutPost := postLayout b W.enough W.mask
abbrev Entry := Entered (W.plan.pricedPolicy W.ip W.tiny W.enough W.mask W.X W.tilt)
noncomputable def offer (v : W.Entry) :=
  options W.layoutPost (.owners C.owners) v.base.before v.base.task

theorem live_menu (num : Fine ρ b T R d) (j : Fin 21) (v : W.Entry) (vm : v∈W.rows)
    (on : W.plan.charged W.tag j v.base.task=true) :
    (v.base.task.base W.layoutPost).length≤(W.offer v).length+cellSize b j/(1000*R^40) ∧
      (99:Rat)/100*sigma*(cellSize b j:Rat)≤((W.offer v).length:Rat) := by
  obtain ⟨flags,cell⟩ := Bool.and_eq_true_iff.mp on
  have go := (Bool.and_eq_true_iff.mp flags).2
  have belongs := of_decide_eq_true cell
  obtain ⟨left,inv,_⟩ := W.D.entered_at W.word W.reach v vm
  obtain ⟨done,hist,split,kept⟩ := inv
  have listed := W.D.walk.actual_task W.word W.reach v vm
  obtain ⟨i,u,um,eq⟩ := (W.plan.post_task_iff W.ip _).mp listed
  have cut : W.plan.postTasks W.ip=done++W.plan.postTask W.ip i u::left := eq ▸ split
  have s := W.stock
  let books := W.books
  have small := (mask_costs W.stock.big num.eps).2.2.2
  have due := W.plan.scheduled_guarded_next W.ip W.enough W.mask books W.sample kept i u cut
    s.t0 s.T0 s.big (Rat.le_trans s.ρfew (by decide +kernel)) s.sizes (fun p => (s.near p).2)
    s.core s.tip W.initialBad (num.micro _) _ (W.check _) (small _)
  have price := due.2.2 (eq ▸ go)
  unfold offer
  rw [←belongs,eq]
  exact price

theorem paid_menus (num : Fine ρ b T R d) (j : Fin 21) (e : Move (cellSize b j)) (em : e∈W.moves j)
    (active : 0<e.weight) :
    e.allowed.Nodup ∧ (99:Rat)/100000*(cellSize b j:Rat)≤(e.allowed.length:Rat) := by
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp em
  have on : W.plan.charged W.tag j v.base.task=true := by
    by_cases h : W.plan.charged W.tag j v.base.task=true
    · exact h
    · rw [local_weight,cost,ite_eq_right h] at active
      omega
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
  have size := (W.live_menu num j v vm on).2
  simp only [localMove,on,ite_true,List.length_map]
  refine ⟨collapse_nd _ _ _ (fun x xm => (offered_here _ _ _ _ xm).1.trans same)
    (options_nodup _ _ _ _),?_⟩
  rw [show (99:Rat)/100000=99/100*sigma by decide +kernel]
  exact size

theorem paid_steps (num : Fine ρ b T R d) (j : Fin 21) (e : Move (cellSize b j)) (em : e∈W.moves j) :
    (e.weight:Rat)≤2*precision R*exactMean F := by
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp em
  rw [local_weight]
  exact W.plan.cost_max W.ip W.tag W.stock num.small j _ (W.D.walk.actual_task W.word W.reach v vm)

theorem missed_guest (num : Fine ρ b T R d) (j : Fin 21) (Y : List (Fin (cellSize b j))) (yd : Y.Nodup)
    (v : W.Entry) (vm : v∈W.rows) (on : W.plan.charged W.tag j v.base.task=true)
    (miss : sees Y (W.plan.localMove W.tag j v)≠true) :
    v.base.task.read.guest∈poorGuests sigma (witnessDensity (precision R)) (W.localMask j) Y := by
  let i := v.base.task.read.guest
  let selected := Y.filter (W.localMask j i)
  let actual := selected.map (location b j)
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
  have nd : actual.Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (location_injective b j eq)) (yd.filter _)
  have nd2 : (W.offer v++actual).Nodup := by
    refine List.nodup_append.mpr ⟨options_nodup _ _ _ _,nd,?_⟩
    intro a am x xm eq
    obtain ⟨y,ym,host⟩ := List.mem_map.mp xm
    have hit : location b j y ∈ W.offer v := by rw [host,←eq]; exact am
    exact miss ((sees_iff _ _).mpr ⟨y,(W.plan.local_allowed W.tag j v on y).mpr hit,(List.mem_filter.mp ym).1⟩)
  have sub : W.offer v++actual⊆v.base.task.base W.layoutPost := by
    intro x xm
    apply (v.base.task.base_condition W.layoutPost x).mpr
    rcases List.mem_append.mp xm with here|yes
    · exact option_in_mask _ _ _ _ _ here
    · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp yes
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((location_label b j y).trans same.symm),
        (List.mem_filter.mp ym).2⟩
  have size := nd2.length_le_of_subset sub
  have cost := (W.live_menu num j v vm on).1
  rw [List.length_append,List.length_map] at size
  have small : selected.length≤cellSize b j/(1000*R^40) := by omega
  have hits : hitCount (W.localMask j) Y i=(selected.length:Rat) := by
    have eq := rowMass_filter Y (W.localMask j i) (fun _ => 1)
    rw [rowMass_const,Rat.one_mul] at eq
    exact eq.symm
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
  change hitCount _ Y i<_
  rw [hits]
  exact Rat.not_le.mp (fun h => Rat.not_le.mpr
    (omission_short W.stock.big _ (cell_pos b W.enough j)) (Rat.le_trans h (Rat.natCast_le_natCast.mpr small)))
theorem schedule : W.rows.map (fun v => v.base.task)=W.plan.postTasks W.ip :=
  W.D.walk.entered_full W.word W.reach W.safe

theorem poor_omitted (num : Fine ρ b T R d) (j : Fin 21) (r : Nat)
    (Y : List (Fin (cellSize b j))) (yd : Y.Nodup)
    (enough : witnessDensity (precision R)*(cellSize b j:Rat)≤(Y.length:Rat)) :
    (omitted ((W.moves j).take r) (sees Y):Rat)≤2*precision R*(cellSize b j:Rat)*exactMean F := by
  let bad := poorGuests sigma (witnessDensity (precision R)) (W.localMask j) Y
  let early := W.rows.take r
  let debt (v : W.Entry) (i : Fin b) :=
    if v.base.task.read.guest=i then (W.plan.cost W.tag j v.base.task:Rat) else 0
  let lost (v : W.Entry) : Rat := if (!sees Y (W.plan.localMove W.tag j v)) then
    ((W.plan.localMove W.tag j v).weight:Rat) else 0
  have reindex : (omitted ((W.moves j).take r) (sees Y):Rat)=rowMass early lost := by
    unfold omitted weight moves
    rw [←rowMass_nat,rowMass_filter,←List.map_take,rowMass_map]
    rfl
  have per (v : W.Entry) (vm : v∈early) : lost v≤rowMass bad (debt v) := by
    have nd : bad.Nodup := (List.nodup_finRange _).filter _
    unfold debt lost
    rw [rowMass_point _ nd,local_weight]
    by_cases paid : v.base.task.read.guest∈bad
    · rw [ite_eq_left paid]
      split
      · exact Rat.le_refl
      · exact Rat.natCast_nonneg
    · rw [ite_eq_right paid]
      split
      · rename_i no
        have zero : ¬W.plan.charged W.tag j v.base.task=true := fun yes =>
          paid (W.missed_guest num j Y yd v (List.take_subset _ _ vm) yes
            (fun h => by simp [h] at no))
        rw [cost,ite_eq_right zero,Rat.natCast_ofNat]
        exact Rat.le_refl
      · exact Rat.le_refl
  have all := rowMass_le early lost (fun v => rowMass bad (debt v)) per
  rw [rowMass_swap] at all
  have bill (i : Fin b) (_ : i∈bad) :
      rowMass early (fun v => debt v i)≤2*exactMean F := by
    have q := (W.plan.batch_cap W.ip W.tag W.stock j ((W.plan.postTasks W.ip).take r)
      ((W.plan.postTasks W.ip).drop r) (List.take_append_drop _ _).symm i).2
    unfold batch at q
    rw [←W.schedule,←List.map_take,rowMass_map] at q
    exact q
  have sum := rowMass_le bad _ _ bill
  rw [rowMass_const] at sum
  rw [reindex]
  apply Rat.le_trans (Rat.le_trans all sum)
  rw [Rat.mul_comm (2*exactMean F),Rat.mul_assoc]
  have e := Rat.mul_le_mul_of_nonneg_right (W.few_poor num j Y yd enough)
    (Rat.le_of_lt W.stock.t0)
  change (bad.length:Rat)*exactMean F≤_ at e
  grind

end Bench

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
