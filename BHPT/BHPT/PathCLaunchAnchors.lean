module
public import BHPT.PathCLongTransport
public import BHPT.PathChestJ2AnchorCensus

@[expose] public section

/-! Whole J2 bank totals from canonical pre-C pairs and the same
physical visit cap. Unlike a random second split, the label sides
are those used by every later stage of this launch. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins CPrecharge Engine
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

def allSevenPairs (I : Exterior C b) :=
  ((realAddresses C).filter (fun a=>lengthAt a==7)).map (endsAt I)

def spentSevenPairs (S : Sweep I) :=
  (S.before.filter (fun a=>lengthAt a==7)).map (endsAt I)

theorem whole_seven_partition (U : LaunchDeck L S j q g n t) :
    (allSevenPairs I).Perm (rosterPairs U.seven.roster ++ spentSevenPairs S) := by
  have h := (U.cover.filter (fun a=>lengthAt a==7)).map (endsAt I)
  have ds : ((DPair.addresses j q).map fun z =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C)).filter (fun a=>lengthAt a==7) = [] := by
    simp [List.filter_map,lengthAt,U.dLength,Function.comp_def]
  have fs : ((List.finRange n).map U.fAddr).filter (fun a=>lengthAt a==7) = [] := by
    simp [List.filter_map,U.fLength,Function.comp_def]
  have es : ((List.finRange t).map U.eAddr).filter (fun a=>lengthAt a==7) =
      (List.finRange t).map U.eAddr := by
    rw [List.filter_map]
    apply congrArg (List.map U.eAddr)
    exact List.filter_eq_self.mpr (fun a _=>beq_iff_eq.mpr (U.eLength a))
  simp only [List.filter_append,ds,fs,es,List.nil_append,List.append_nil,List.map_append,List.map_map] at h
  exact h.symm.trans (List.perm_append_comm (l₁:=spentSevenPairs S)
    (l₂:=rosterPairs U.seven.roster))

private theorem filter_sum_le {α : Type} (P : List α) (f : α→Nat) (g : α→Bool) :
    ((P.filter g).map f).sum≤(P.map f).sum := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons p P ih =>
    by_cases h : g p=true
    · simpa only [List.filter_cons,h,ite_true,List.map_cons,List.sum_cons] using Nat.add_le_add_left ih (f p)
    · have hn := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons,hn,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
      omega

theorem paidIncidenceBound (S : Sweep I) (select : CropAddress C → Bool) (x : V) :
    endIncidence x ((S.before.filter select).map (endsAt I)) ≤
      column (visits (Work.entries S.bills)) x := by
  have perm := S.jobs.map S.labels.owner
  unfold Sweep.before
  rw [←ends_permute x ((perm.filter _).map _)]
  unfold endIncidence
  simp only [List.filter_map,List.map_map,column,visits,
    List.countP_flatMap,Work.entries,List.map_map]
  let countP (p : SweepBill I) := (sites p.entry).countP (fun y=>y==x)
  let f (p : SweepBill I) := point x (startAt I (S.labels.owner p.job)) +
    point x (stopAt I (S.labels.owner p.job))
  change (((S.bills.filter (fun p=>select (S.labels.owner p.job))).map f).sum) ≤
    (S.bills.map countP).sum
  have comp : ∀ p∈S.bills, f p ≤ countP p := by
    intro p hp
    have left := S.labels.left p.job (S.listed hp)
    have right := S.labels.right p.job (S.listed hp)
    have l : startAt I (S.labels.owner p.job)=p.walk.site 0 :=
      left.2.symm.trans (p.fixed _ left.1).symm
    have r : stopAt I (S.labels.owner p.job)=p.walk.site (Fin.last p.job.length) :=
      right.2.symm.trans (p.fixed _ right.1).symm
    have neq : startAt I (S.labels.owner p.job) ≠ stopAt I (S.labels.owner p.job) := by
      intro e
      let a := S.labels.owner p.job
      have h : OddActual.image I a.1 (a.2,false) = OddActual.image I a.1 (a.2,true) := e
      have impossible := congrArg Prod.snd (OddActual.image_inj I a.1 h)
      contradiction
    have sub : (endsList I (S.labels.owner p.job)) ⊆ sites p.entry := by
      intro y hy
      rcases (show y=startAt I (S.labels.owner p.job) ∨ y=stopAt I (S.labels.owner p.job)
        from by simpa only [endsList,List.mem_cons,List.not_mem_nil,or_false] using hy) with z|z
      · exact List.mem_map.mpr ⟨0,List.mem_finRange _,(z.trans l).symm⟩
      · exact List.mem_map.mpr ⟨Fin.last _,List.mem_finRange _,(z.trans r).symm⟩
    have nd : (endsList I (S.labels.owner p.job)).Nodup := by simp [endsList,neq]
    have k := List.Nodup.length_le_of_subset
      (nd.filter (fun y=>y==x))
      (l₂:=(sites p.entry).filter (fun y=>y==x))
      (fun y h=>List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)
    simp only [←List.countP_eq_length_filter,List.countP_cons,List.countP_nil,
      endsList,beq_iff_eq] at k
    simpa only [f,countP,point,eq_comm,Nat.zero_add,Nat.add_comm] using k
  have m := DegreeLedger.sum_map_le
    (S.bills.filter (fun p=>select (S.labels.owner p.job))) f countP
    (fun p h=>comp p (List.mem_filter.mp h).1)
  exact Nat.le_trans m (filter_sum_le _ _ _)

theorem launch_anchor_total (U : LaunchDeck L S j q g n t)
    {c ξ : Rat} {s : Nat}
    (raw : ∀ x, x ≠ L.special → Near (endIncidence x (allSevenPairs I):Rat) c ξ)
    (hostCap : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤s)
    (side : Bool) : Near (anchorTotal U.seven side:Rat) (t:Rat) ((b:Rat)*(ξ+(s:Rat))) := by
  refine J2AnchorCensus.after_C_anchors U.seven L (launchSide_left L) (launchSide_right L)
    U.eAway (allSevenPairs I) (spentSevenPairs S) ?_ raw ?_ side
  · intro x
    rw [←ends_concat]
    exact ends_permute x (whole_seven_partition U)
  · intro x ax
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans (paidIncidenceBound S (fun a=>lengthAt a==7) x) (hostCap x ax))

end BHPT.PathCase.StageG.CPanel
