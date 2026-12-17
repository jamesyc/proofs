module
public import BHPT.PathCJ1OddPartition
public import BHPT.PathCaseJ1MateCount

@[expose] public section

/-! Use the actual mate statistic of the one Stage C permutation.
The final eleven-edge stock is a permutation of the post-odd
occurrences, so no second sample or independent diagonal test is needed. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge Relabel J1Census
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem oddLong_active (S : Sweep I) (owner : Fin g→Fin m) (o : V)
    (specialPaid : ∀ a,startAt I a=o ∨ stopAt I a=o → a∈S.before) :
    ∀ p∈oddLongPairs S owner,p.1≠o ∧ p.2≠o ∧ p.1≠p.2 := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  have no := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ha).2).2
  refine ⟨fun e=>no (specialPaid a (.inl e)),fun e=>no (specialPaid a (.inr e)),?_⟩
  intro h
  have e : OddActual.image I a.1 (a.2,false) = OddActual.image I a.1 (a.2,true) := h
  have bad := congrArg Prod.snd (OddActual.image_inj I a.1 e)
  contradiction

theorem oddLong_true_invoice (U : LaunchDeck L T j q g n t)
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (lengths : ∀ a∈X,lengthAt a=7) :
    (allLongPairs U).Perm (oddLongPairs S U.fOwner++oddSpentLong S U.fOwner) := by
  have e : X.filter (longSelect U)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx h
    have k := (Bool.and_eq_true_iff.mp h).1
    rw [lengths x hx] at k
    contradiction
  have peel : spentLongPairs U=oddSpentLong S U.fOwner := by
    simp only [spentLongPairs,oddSpentLong,before,List.filter_append,e,List.append_nil]
    rfl
  have p := whole_long_partition U
  rw [peel] at p
  exact p.trans ((oddLong_retained U before lengths).symm.append_right _)

theorem oddLong_paid_star (S : Sweep I) (owner : Fin g→Fin m) (x : V) :
    (star (oddSpentLong S owner) x).length ≤ column (visits (Work.entries S.bills)) x := by
  rw [star_size_incidence]
  · exact paidIncidenceBound S (namedJ1 owner) x
  · intro p h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    intro e
    have k : OddActual.image I a.1 (a.2,false) = OddActual.image I a.1 (a.2,true) := e
    have bad := congrArg Prod.snd (OddActual.image_inj I a.1 k)
    contradiction

theorem oddLong_star_center (U : LaunchDeck L T j q g n t)
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (lengths : ∀ a∈X,lengthAt a=7) (x : V)
    {center ξ : Rat} {r : Nat}
    (specialPaid : ∀ a,startAt I a=L.special ∨ stopAt I a=L.special→a∈S.before)
    (raw : Near (endIncidence x (allLongPairs U):Rat) center ξ)
    (hostCap : column (visits (Work.entries S.bills)) x≤r) :
    Near ((star (oddLongPairs S U.fOwner) x).length:Rat) center (ξ+(r:Rat)) := by
  have p := ends_permute x (oddLong_true_invoice U before lengths)
  rw [ends_concat] at p
  have valid (y : V×V) (m : y∈oddLongPairs S U.fOwner) : y.1≠y.2 :=
    (oddLong_active S U.fOwner L.special specialPaid y m).2.2
  rw [←star_size_incidence _ _ valid] at p
  have h := congrArg (fun q : Nat=>(q:Rat)) p
  simp only [Rat.natCast_add] at h
  have p' : (endIncidence x (oddSpentLong S U.fOwner):Rat)≤(r:Rat) := by
    have eq := star_size_incidence (oddSpentLong S U.fOwner) x (fun y hy k=>by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      have e : OddActual.image I a.1 (a.2,false) = OddActual.image I a.1 (a.2,true) := k
      have bad := congrArg Prod.snd (OddActual.image_inj I a.1 e)
      contradiction)
    rw [←eq]
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans (oddLong_paid_star S U.fOwner x) hostCap)
  have p0 : (0:Rat)≤(endIncidence x (oddSpentLong S U.fOwner):Rat) := Rat.natCast_nonneg
  obtain ⟨u,d⟩ := raw
  constructor <;> grind only

/-- The sample's star is of the post-odd stock, which is untouched by
the subsequent matched-seven sweep. The remaining incidences center
the diagonal by conservation, rather than assuming a new raw test. -/
theorem oddLong_mate_launch (o : V) (W : List V) (len : W.length=2*b) (nd : W.Nodup)
    (out : o∉W) (cover : ∀ x,x≠o → x∈W) (U : LaunchDeck (layoutOfDraw o W len nd out cover) T j q g n t)
    {X : List (CropAddress C)} (_before : T.before=S.before++X)
    (_lengths : ∀ a∈X,lengthAt a=7)
    (_specialPaid : ∀ a,startAt I a=o ∨ stopAt I a=o → a∈S.before)
    {z long rawErr : Rat} {r : Nat}
    (_raw : ∀ x≠o, Near (endIncidence x (allLongPairs U):Rat) (2*long) rawErr)
    (_hostCap : ∀ x≠o, column (visits (Work.entries S.bills)) x≤r)
    (_sample : ∀ x≠o, Near (mateScore (oddLongPairs S U.fOwner) x W)
      ((star (oddLongPairs S U.fOwner) x).length/2:Rat) z) :
    (∀ a i k, Near (requestsOn U.seven.side
      (FStock.named (layoutOfDraw o W len nd out cover) a i) k (requestsOf U.long):Rat)
      long (z+(rawErr+(r:Rat))/2)) ∧
    (∀ a, Near (longDiag U.long U.seven.side a:Rat) ((n:Rat)/4)
      ((b:Rat)*(z+(rawErr+(r:Rat))/2))) := by
  let B := oddLongPairs S U.fOwner
  let L := layoutOfDraw o W len nd out cover
  have p : (B.map canon).Perm ((requestsOf U.long++[]).map canon) := by
    simp only [List.append_nil]
    exact (oddLong_retained U _before _lengths).map canon
  have st : ∀ x≠o, Near ((star B x).length:Rat) (2*long) (rawErr+(r:Rat)) :=
    fun x hx=>oddLong_star_center U _before _lengths x _specialPaid (_raw x hx) (_hostCap x hx)
  have a : ∀ p∈B,p.1≠o ∧ p.2≠o := fun p hp=>
    ⟨(oddLong_active S U.fOwner o _specialPaid p hp).1,(oddLong_active S U.fOwner o _specialPaid p hp).2.1⟩
  have z0 : ∀ x : V, x≠o → ((J1Census.star [] x).length:Rat)≤0 := fun _ _=>Rat.le_refl
  have h := after_C_mate_stars o W len nd out cover B [] U.long p U.seven.side
    (launchSide_left L) (launchSide_right L) a st z0 _sample
  simpa only [Rat.add_zero] using h

end BHPT.PathCase.StageG.CPanel
