module
public import BHPT.PathCLaunchScatter

@[expose] public section

/-! The original J1 endpoint observations and the exact retained F
requests use one side map. A paid path costs at most one in a chosen
diagonal's global count and at most one per incident host star. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

def longSelect (U : LaunchDeck L S j q g n t) (a : CropAddress C) : Bool :=
  (lengthAt a==11) && decide (∃ i,U.fOwner i=a.1)

def allLongPairs (U : LaunchDeck L S j q g n t) :=
  ((realAddresses C).filter (longSelect U)).map (endsAt I)

def spentLongPairs (U : LaunchDeck L S j q g n t) :=
  (S.before.filter (longSelect U)).map (endsAt I)

theorem whole_long_partition (U : LaunchDeck L S j q g n t) :
    (allLongPairs U).Perm (requestsOf U.long ++ spentLongPairs U) := by
  have h := (U.cover.filter (longSelect U)).map (endsAt I)
  have ds : ((DPair.addresses j q).map fun z =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C)).filter (longSelect U) = [] := by
    have h (k : Fin j) : ¬(∃ i,U.fOwner i=U.dOwner k) := fun ⟨i,eq⟩=>U.dF k i eq.symm
    simp [List.filter_map,longSelect,h,Function.comp_def]
  have es : ((List.finRange t).map U.eAddr).filter (longSelect U) = [] := by
    simp [List.filter_map,longSelect,U.eLength,Function.comp_def]
  have fs : ((List.finRange n).map U.fAddr).filter (longSelect U) =
      (List.finRange n).map U.fAddr := by
    rw [List.filter_map]
    apply congrArg (List.map U.fAddr)
    apply List.filter_eq_self.mpr
    intro a _
    simp only [Function.comp_apply,longSelect,Bool.and_eq_true_iff]
    exact ⟨beq_iff_eq.mpr (U.fLength a),decide_eq_true ⟨U.fGuest a,(U.fGuestEq a).symm⟩⟩
  simp only [List.filter_append,ds,fs,es,List.nil_append,List.append_nil,List.map_append,List.map_map] at h
  exact h.symm.trans (List.perm_append_comm (l₁:=spentLongPairs U) (l₂:=requestsOf U.long))

def diagonalTest (side : V→Bool) (z : Bool) (p : V×V) : Bool :=
  (side p.1==z) && (side p.2==z)

private theorem diag_count (U : LaunchDeck L S j q g n t) (z : Bool) :
    longDiag U.long (launchSide L) z = (requestsOf U.long |>.countP (diagonalTest (launchSide L) z):Int) := by
  unfold longDiag
  induction requestsOf U.long with
  | nil => rfl
  | cons p P ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
    by_cases a : launchSide L p.1=z <;> by_cases c : launchSide L p.2=z <;>
      simp [EFlip.diagonal,diagonalTest,a,c,Int.add_comm]

theorem launch_long_diag (U : LaunchDeck L S j q g n t) (z : Bool) {ξ : Rat} {s : Nat}
    (raw : Near ((allLongPairs U).countP (diagonalTest (launchSide L) z):Rat)
      ((allLongPairs U).length/4:Rat) ξ)
    (paid : (spentLongPairs U).length≤s) :
    Near (longDiag U.long (launchSide L) z:Rat) ((n:Rat)/4) (ξ+(s:Rat)) := by
  rw [diag_count,Rat.intCast_natCast]
  have h := whole_long_partition U
  have hn := h.length_eq
  simp only [List.length_append,requestsOf,List.length_map,List.length_finRange] at hn
  have ctr : ((allLongPairs U).length:Rat)/4 = (n:Rat)/4+((spentLongPairs U).length:Rat)/4 := by
    rw [hn,Rat.natCast_add]
    simp only [Rat.div_def,Rat.add_mul]
  rw [ctr] at raw
  have k := congrArg (fun x : Nat => (x:Rat)) (h.countP_eq (p:=diagonalTest (launchSide L) z))
  simp only [List.countP_append,Rat.natCast_add] at k
  have j0 : (0:Rat)≤((spentLongPairs U).countP (diagonalTest (launchSide L) z):Rat) := Rat.natCast_nonneg
  have j1 : ((spentLongPairs U).countP (diagonalTest (launchSide L) z):Rat)≤(s:Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans List.countP_le_length paid)
  have y0 : (0:Rat)≤((spentLongPairs U).length:Rat)/4 := by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  have y1 : ((spentLongPairs U).length:Rat)/4≤(s:Rat) := by
    have a : ((spentLongPairs U).length:Rat)≤(s:Rat) := Rat.natCast_le_natCast.mpr paid
    have b : (0:Rat)≤(s:Rat) := Rat.natCast_nonneg
    apply Rat.le_of_mul_le_mul_right _ (show (0:Rat)<4 by decide)
    rw [Rat.div_mul_cancel (by decide : (4:Rat)≠0)]
    grind only
  obtain ⟨a,c⟩ := raw
  constructor <;> grind only

private theorem request_le_incidence (W : List (V×V)) (side : V→Bool) (x : V) (k : Bool) :
    requestsOn side x k W ≤ endIncidence x W := by
  unfold requestsOn endIncidence
  induction W with
  | nil => exact Nat.le_refl 0
  | cons p P ih =>
    rw [List.countP_cons,List.map_cons,List.sum_cons]
    have h : (if decide (x=p.1 ∨ x=p.2) && ((side p.1==side p.2)==k) then 1 else 0 : Nat) ≤
        point x p.1 + point x p.2 := by
      by_cases a : x=p.1 <;> by_cases b : x=p.2 <;>
        by_cases c : (side p.1==side p.2)==k <;> simp [point,a,b,c]
    omega

theorem launch_long_star (U : LaunchDeck L S j q g n t) (x : V) (k : Bool)
    {center ξ : Rat} {s : Nat}
    (raw : Near (requestsOn (launchSide L) x k (allLongPairs U):Rat) center ξ)
    (hostCap : column (visits (Work.entries S.bills)) x≤s) :
    Near (requestsOn (launchSide L) x k (requestsOf U.long):Rat) center (ξ+(s:Rat)) := by
  have h := request_le_incidence (spentLongPairs U) (launchSide L) x k
  have p : (requestsOn (launchSide L) x k (spentLongPairs U):Rat)≤(s:Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans h (Nat.le_trans (paidIncidenceBound S (longSelect U) x) hostCap))
  have q := congrArg (fun n : Nat => (n:Rat)) ((whole_long_partition U).countP_eq
    (p:=fun p=>decide (x=p.1 ∨ x=p.2) && ((launchSide L p.1==launchSide L p.2)==k)))
  rw [List.countP_append,Rat.natCast_add] at q
  change (requestsOn (launchSide L) x k (allLongPairs U):Rat) =
    (requestsOn (launchSide L) x k (requestsOf U.long):Rat) +
      (requestsOn (launchSide L) x k (spentLongPairs U):Rat) at q
  have n0 : (0:Rat)≤(requestsOn (launchSide L) x k (spentLongPairs U):Rat) := Rat.natCast_nonneg
  obtain ⟨a,c⟩ := raw
  constructor <;> grind only

end BHPT.PathCase.StageG.CPanel
