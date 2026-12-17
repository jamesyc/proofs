module
public import BHPT.AtomPinJointSet

@[expose] public section

/-! The old skeleton needs bounded occupation, not a particular
randomized allocation. These extra exclusions are paid using
fixed source weights and the real current cap; every chosen
placement is still a legal positive-mass original skeleton move. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g b : Nat}

private theorem exists_outside_of_cap (f : Fin v→Rat) (Y : List (Fin v)) (p : Rat)
    (norm : anchorSum f=1) (bounds : ∀ y,0≤f y ∧ f y≤p)
    (fits : (Y.length:Rat)*p<1) :
    ∃ y,0<f y ∧ y∉Y := by
  by_cases e : ∃ y,0<f y ∧ y∉Y
  · exact e
  · let T := (List.finRange v).filter (fun y => decide (y∈Y))
    have sub : T⊆Y := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    have len := List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) sub
    have p0 : 0≤p := by
      have n : 0<v := by
        by_cases v0 : v=0
        · subst v
          have bad : (0:Rat)=1 := norm
          exact False.elim ((by decide : ¬(0:Rat)=1) bad)
        · omega
      exact Rat.le_trans (bounds ⟨0,n⟩).1 (bounds ⟨0,n⟩).2
    have total : (T.map f).sum=1 := by
      unfold T
      rw [sum_filter_as_ite]
      have h : (fun y => if decide (y∈Y) then f y else 0)=f := by
        funext y
        by_cases q : y∈Y
        · simp [q]
        · have zero : f y=0 := Rat.le_antisymm (Rat.not_lt.mp (fun z => e ⟨y,z,q⟩)) (bounds y).1
          simp [q,zero]
      rw [h]
      exact norm
    have over := rat_sum_map_le T f (fun _ => p) (fun y _ => (bounds y).2)
    rw [total,rat_sum_const] at over
    have impossible := Rat.le_trans over (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) p0)
    exact False.elim ((Rat.not_lt.mpr impossible) fits)

structure SkeletonBill (g b : Nat) where
  guest : Fin g
  weight : Fin b→Nat

abbrev SkeletalHistory (v g b : Nat) := List (SkeletonBill g b×Fin v)

def SkeletalHistory.charge (A : SkeletalHistory v g b) (r : Fin b) : List (Fin v) :=
  A.flatMap (fun p => List.replicate (p.1.weight r) p.2)

def totalBills (W : List (SkeletonBill g b)) (r : Fin b) : Nat :=
  (W.map (fun a => a.weight r)).sum

theorem SkeletalHistory.charge_length (A : SkeletalHistory v g b) (r : Fin b) :
    (A.charge r).length=totalBills (A.map Prod.fst) r := by
  induction A with
  | nil => rfl
  | cons h A ih =>
    simp only [SkeletalHistory.charge,totalBills] at ih
    simp only [SkeletalHistory.charge,List.flatMap_cons,List.length_append,List.length_replicate,
      List.map_cons,totalBills,List.sum_cons,ih]

theorem SkeletalHistory.count_add (A : SkeletalHistory v g b) (a : SkeletonBill g b)
    (y x : Fin v) (r : Fin b) :
    labelMultiplicity ((A++[(a,y)]).charge r) x=
      labelMultiplicity (A.charge r) x+(if y=x then a.weight r else 0) := by
  simp [SkeletalHistory.charge,labelMultiplicity,List.flatMap_append,List.countP_append,List.countP_replicate]

def SkeletalHistory.targets (A : SkeletalHistory v g b) (cap : Fin b→Nat) : List (Fin v) :=
  (List.finRange b).flatMap (fun r => saturatedLabels (A.charge r) (cap r))

private theorem lengths_pay {α β : Type} (L : List α) (F : α→List β) (q : α→Nat)
    (each : ∀ a∈L,(F a).length≤q a) :
    (L.flatMap F).length≤(L.map q).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (each a List.mem_cons_self) (ih (fun y h => each y (List.mem_cons_of_mem _ h)))

theorem SkeletalHistory.target_count (A : SkeletalHistory v g b) (cap room : Fin b→Nat)
    (positive : ∀ r,0<cap r) (fit : ∀ r,(A.charge r).length≤room r*cap r) :
    (A.targets cap).length≤Series room := by
  rw [SkeletalHistory.targets,Orientation.series_map]
  exact lengths_pay _ _ room (fun r _ => saturated_labels_bound _ _ _ (positive r) (fit r))

theorem SkeletalHistory.charge_after (A : SkeletalHistory v g b) (a : SkeletonBill g b)
    (cap width : Fin b→Nat) (w : ∀ r,a.weight r≤width r)
    (before : ∀ r x,labelMultiplicity (A.charge r) x≤cap r+width r)
    (x : Fin v) (kept : x∉A.targets cap) :
    ∀ r y,labelMultiplicity ((A++[(a,x)]).charge r) y≤cap r+width r := by
  intro r y
  rw [A.count_add a x y r]
  by_cases xy : x=y
  · subst y
    have ok : x∉saturatedLabels (A.charge r) (cap r) := by
      intro z
      exact kept (List.mem_flatMap.mpr ⟨r,List.mem_finRange _,z⟩)
    have n := not_saturated_label ok
    have wr := w r
    simp only [ite_true]
    omega
  · simpa only [ite_eq_right xy,Nat.add_zero] using before r y

structure SkeletonWeightedPlan {H : List (HubPlacement v g)} (W : List (SkeletonBill g b)) where
  base : SkeletonPlan H (W.map SkeletonBill.guest)
  cap : Fin b→Nat
  width : Fin b→Nat
  room : Fin b→Nat
  positive : ∀ r,0<cap r
  width_ok : ∀ a∈W,∀ r,a.weight r≤width r
  total_ok : ∀ r,totalBills W r≤room r*cap r
  sparse : (Series room:Rat)*(2*base.env/(v:Rat))<1

theorem total_bill_append (L R : List (SkeletonBill g b)) (r : Fin b) :
    totalBills (L++R) r=totalBills L r+totalBills R r := by simp [totalBills]

theorem SkeletonWeightedPlan.complete_from {H : List (HubPlacement v g)} {W : List (SkeletonBill g b)}
    (P : SkeletonWeightedPlan (H:=H) (v:=v) W) (v0 : 0<v) :
    ∀ (todo : List (SkeletonBill g b)) (A : List (HubPlacement v g)) (past : SkeletalHistory v g b),
      past.map Prod.fst++todo=W →
      (A.map HubPlacement.guest++todo.map SkeletonBill.guest).Perm (W.map SkeletonBill.guest) →
      (∀ y,(hostGuests A y).length≤P.base.cap) →
      (∀ r x,labelMultiplicity (past.charge r) x≤P.cap r+P.width r) →
      ∃ B,∃ done : SkeletalHistory v g b,
        SkeletonRun P.base (todo.map SkeletonBill.guest) A B ∧
        done.map Prod.fst=todo ∧
        B=(done.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse++A ∧
        ∀ r x,labelMultiplicity ((past++done).charge r) x≤P.cap r+P.width r := by
  intro todo
  induction todo with
  | nil =>
    intro A past _ _ _ cap
    exact ⟨A,[],.nil A,rfl,rfl,by simpa using cap⟩
  | cons a todo ih =>
    intro A past orders bal cap tax
    have size (r : Fin b) : (past.charge r).length≤P.room r*P.cap r := by
      rw [past.charge_length]
      have q := P.total_ok r
      have eq := congrArg (fun steps => totalBills steps r) orders
      rw [total_bill_append] at eq
      omega
    have len := past.target_count P.cap P.room P.positive size
    let w := 2*P.base.env/(v:Rat)
    have w0 : 0≤w := Rat.mul_nonneg (Rat.mul_nonneg (by decide) P.base.env_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    have money : ((past.targets P.cap).length:Rat)*w<1 := by
      have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) w0
      have sat := P.sparse
      change (Series P.room:Rat)*w<1 at sat
      grind
    obtain ⟨norm,bounds,supp,_⟩ := P.base.actual_stage v0 A ((a::todo).map SkeletonBill.guest) bal cap a.guest
    obtain ⟨y,py,no⟩ := exists_outside_of_cap (P.base.mass A a.guest) (past.targets P.cap) w norm bounds money
    have legal := supp y py
    have aroom := (allowed_skeleton_rules legal).2.2.2.2.2.2
    have cap' := host_cap_preserved A a.guest y P.base.cap cap aroom
    have bal' : ((addSkeleton A a.guest y).map HubPlacement.guest++todo.map SkeletonBill.guest).Perm
        (W.map SkeletonBill.guest) :=
      (List.perm_middle (a:=a.guest) (l₁:=A.map HubPlacement.guest) (l₂:=todo.map SkeletonBill.guest)).symm.trans bal
    have aw : a∈W := by rw [←orders]; exact List.mem_append_right _ List.mem_cons_self
    have taxes := past.charge_after a P.cap P.width (P.width_ok a aw) tax y no
    have more : (past++[(a,y)]).map Prod.fst++todo=W := by
      simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using orders
    obtain ⟨B,done,tr,eq,place,low⟩ := ih (addSkeleton A a.guest y) (past++[(a,y)]) more bal' cap' taxes
    refine ⟨B,(a,y)::done,.cons py legal tr,?_,?_,?_⟩
    · simp only [List.map_cons,eq]
    · rw [place]
      simp [addSkeleton,List.reverse_cons,List.append_assoc]
    · simpa only [List.append_assoc,List.singleton_append] using low

/-- Real skeleton placement with all original source-row charge
caps simultaneously. Every extra excluded host is counted using
an actual prior charge; no favorable sample or drift is needed. -/
theorem SkeletonWeightedPlan.complete {H : List (HubPlacement v g)} {W : List (SkeletonBill g b)}
    (P : SkeletonWeightedPlan (H:=H) (v:=v) W) (v0 : 0<v) :
    ∃ B,∃ done : SkeletalHistory v g b,
      SkeletonRun P.base (W.map SkeletonBill.guest) [] B ∧ done.map Prod.fst=W ∧
      B=(done.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      ∀ r x,labelMultiplicity (done.charge r) x≤P.cap r+P.width r := by
  obtain ⟨B,L,tr,a,rev,cap⟩ := P.complete_from v0 W [] [] rfl (List.Perm.refl _)
    (fun _=>Nat.zero_le _) (fun _ _=>Nat.zero_le _)
  exact ⟨B,L,tr,a,by simpa only [List.append_nil] using rev,cap⟩

end BHPT.AtomPrep.PinMerge
