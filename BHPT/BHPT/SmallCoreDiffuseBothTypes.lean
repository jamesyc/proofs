module
public import BHPT.SmallCoreDiffuseRawBlock
public import BHPT.SmallCoreDiffuseMixedPayment

@[expose] public section

/-! VL §§3.1,4 on one accepted deterministic placement. The two
comparisons do not involve separately chosen samples or trajectories.
The measured sample is paid exactly once in the ordinary price. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
open Internal
namespace Bench
variable (W : Bench C T R d)
noncomputable def retag (off : W.tiny=false) (tag : Bool) : Bench C T R d :=
  { W with tag:=tag, deterministic:=by rw [off]; rfl }

theorem both (off : W.tiny=false) (num : Fine ρ b T R d)
    (test : ∀ tag,(W.retag off tag).Test) (small : precision R≤sampleAlpha/1000000) :
    CellSpread (W.plan.largeBills W.ip W.X (W.D.walk.realized W.word))
      (26000*precision R*exactMean F) ∧
    ∀ x,(90:Rat)/100*exactMean F≤W.plan.goodBook (W.D.walk.realized W.word)
        (W.plan.postTasks W.ip) W.plan.ordinaryFlag x ∧
      (W.plan.goodBook (W.D.walk.realized W.word) (W.plan.postTasks W.ip)
        W.plan.ordinaryFlag x:Rat)≤(11:Rat)/10*exactMean F := by
  let O := W.retag off true
  let B := W.retag off false
  refine ⟨?_,O.ordinary_bands num (test true) rfl small⟩
  intro x y same
  have o := O.adjusted_spread num (test true) x y same
  have b := B.adjusted_spread num (test false) x y same
  have split (x : Fin _) :
      W.plan.largeBills W.ip W.X (W.D.walk.realized W.word) x=O.adjusted x+B.adjusted x := by
    change O.adjusted x+B.raw x=O.adjusted x+((0:Rat)+B.raw x)
    rw [Rat.zero_add]
  rw [split,split]
  grind

/-- The end of this successful native walk has the very same guests,
the original core edges, and at most KT live users at each host. -/
theorem finish :
    ∃ xs,Trace W.layoutPost (.owners C.owners) (W.plan.carriedLedger W.ip W.X)
      (W.plan.postTasks W.ip) xs (W.D.walk.realized W.word) ∧
    (∀ i,((W.D.walk.realized W.word).block.live i).Perm (F i).coreLabels) ∧
    ∀ x,((W.D.walk.realized W.word).block.usersOf x).length≤PaperPressure.K R*T := by
  let s := W.stock
  have size := W.enough
  have upper := fun i => (s.near i).2
  have actual := W.plan.actual_post_prefix W.ip (List.Subset.refl _)
  obtain ⟨left,_,inv,ending⟩ := W.D.endpoint W.word W.reach
  have empty := ending.resolve_right (by rw [W.safe]; decide)
  obtain ⟨done,hist,split,kept⟩ := inv
  have whole : done=W.plan.postTasks W.ip := by simpa [empty] using split.symm
  subst done
  obtain ⟨post,_⟩ := W.plan.guarded_good_prefix_caps W.ip kept actual s.sizes upper
    s.tip s.t0 (by omega) (Rat.le_trans s.ρfew (by decide +kernel))
  have full := W.plan.post_schedule_covers_core W.ip W.sample post
  have ⟨old,oldDistinct⟩ := W.sample.paid_originals C.safe_start.2.1 C.safe_start.2.2.1
  have ⟨paid,unique⟩ := post.paid_originals old oldDistinct
  have deg := W.plan.guarded_good_prefix_degree W.ip W.sample kept actual s.t0 s.T0 s.big
    (Rat.le_trans s.ρfew (by decide +kernel)) (by omega) s.sizes upper s.core s.tip W.initialBad
  exact ⟨hist,post,full,fun x => Nat.le_trans
    (live_core_model_degree _ paid unique full s.two x) (deg x)⟩

end Bench
end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
