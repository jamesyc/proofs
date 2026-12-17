module
public import BHPT.PathCLaunchDraw
public import BHPT.PathCMatchedFromB

@[expose] public section

/-! Connect the chronological C receipts, one fixed pre-draw menu,
and the actual launch books. Only raw graph/guest observations and
scalar prices are passed to later D–G lemmas. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge ConditionalBanks
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem postC_untouched_bills {X : List (CropAddress C)}
    (before : T.before=S.before++X)
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (i : Fin m) (off : ∀ a∈X,a.1≠i) : ∀ p∈P,p.job.guest≠i := by
  have eq := paid_column_unchanged i before off
  have count (U : Sweep I) : (U.bills.filter (fun p=>p.job.guest==i)).length =
      column (U.before.map Sigma.fst) i := by
    simpa only [Work.entries,List.filter_map,List.length_map,Work.Bill.entry,Function.comp_def] using U.entryCount i
  rw [←count T,←count S] at eq
  rw [bills,List.filter_append,List.filter_map,List.length_append,List.length_map] at eq
  have length_eq : (P.filter (fun p=>p.job.guest==i)).length=0 := by
    change (S.bills.filter (fun p=>p.job.guest==i)).length+
        (P.filter (fun p=>p.job.guest==i)).length =
        (S.bills.filter (fun p=>p.job.guest==i)).length at eq
    omega
  intro p hp same
  have hi : p∈P.filter (fun w=>w.job.guest==i) := List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr same⟩
  rw [List.length_eq_zero_iff.mp length_eq] at hi
  exact List.not_mem_nil hi

theorem only_sevens_off {X : List (CropAddress C)} (len : ∀ a∈X,lengthAt a=7)
    (i : Fin m) (k : ∀ a : Fin ((C i).count),lengthAt (⟨i,a⟩ : CropAddress C)=11) :
    ∀ a∈X,a.1≠i := by
  intro a ha eq
  obtain ⟨u,c⟩ := a
  change u=i at eq
  subst u
  exact (by decide : (11:Nat)≠7) ((k c).symm.trans (len _ ha))

variable {dOwner : Fin j→Fin m} {fOwner : Fin g→Fin m} {raw : Fin m→Fin (hostOrder b)→Bool}
variable {o : Fin (hostOrder b)} {z : Rat}

theorem actual_routes (W : OddLaunchDraw S o raw dOwner fOwner z)
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (len : ∀ a∈X,lengthAt a=7)
    (special : ∀ a,startAt I a=o∨stopAt I a=o→a∈S.before)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false)
    (dInj : ∀ {i k},dOwner i=dOwner k→i=k)
    (fInj : ∀ {i k},fOwner i=fOwner k→i=k)
    (apart : ∀ i k,dOwner i≠fOwner k)
    (dLengths : ∀ i a,lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11)
    (fLengths : ∀ i a,lengthAt (⟨fOwner i,a⟩ : CropAddress C)=11)
    (cover : ∀ a : CropAddress C,lengthAt a=7 ∨
      (lengthAt a=11 ∧ ((∃ i,dOwner i=a.1) ∨ (∃ i,fOwner i=a.1))))
    (dSize : ∀ i,(C (dOwner i)).count=q+1)
    (dOnce : ∀ i,column (S.before.map Sigma.fst) (dOwner i)=1)
    (fSize : ∀ i,(C (fOwner i)).count=g) (g2 : 2≤g)
    (fOnce : ∀ i,column (S.before.map Sigma.fst) (fOwner i)≤1)
    {d ξ F : Rat} {r : Nat}
    (caps : SweepCaps T W.layout r)
    (bn : 1≤b) (ξ0 : 0≤ξ) (density : 0≤d ∧ d≤1)
    (rows : ∀ i,Marginal (oddPalette o) o I.residual d ξ (raw (dOwner i)) F)
    (supply : (q:Rat)+radius (2*(2*r)) (11+6*r) ξ z≤F*F*(b:Rat)) :
    SweepRoutes T W.layout dOwner fOwner q raw := by
  have offD (a) (ha : a∈X) (i) : dOwner i≠a.1 :=
    (only_sevens_off len (dOwner i) (dLengths i) a ha).symm
  have offF (a) (ha : a∈X) (i) : fOwner i≠a.1 :=
    (only_sevens_off len (fOwner i) (fLengths i) a ha).symm
  have f := stageC_long_sizes before offF fSize g2 fLengths @fInj fOnce
  refine ⟨@dInj,@fInj,apart,?_,closed,stageC_short_sizes before offD dSize dOnce,
    fun i a _=>dLengths i a,fun a _=>cover a,?_,?_,f.1,f.2⟩
  · intro a h
    exact before.symm ▸ List.mem_append_left _ (special a h)
  · intro a ha i
    have first : lengthAt a=7 := beq_iff_eq.mp (List.mem_filter.mp ha).2
    obtain ⟨x,a⟩ := a
    intro same
    change fOwner i=x at same
    subst x
    exact (by decide : (11:Nat)≠7) ((fLengths i a).symm.trans first)
  · exact d_supply_from_draw dOwner raw caps (oddPalette_len o) bn ξ0 density W.tests closed
      (fun i=>⟨raw_registered S o raw dOwner _,rows i⟩) supply

theorem d_menu_from_actual (W : OddLaunchDraw S o raw dOwner fOwner z)
    (P : SweepRoutes T W.layout dOwner fOwner q raw)
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (billsNew : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++billsNew.map (Work.Bill.lift S.remainder_sub))
    (len : ∀ a∈X,lengthAt a=7)
    (dLengths : ∀ i a,lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11) :
    required P.launch.short.before ⊆ registeredRows S o raw dOwner :=
  postC_registered W.layout raw dOwner billsNew bills (fun p hp i=>
    postC_untouched_bills before billsNew bills _ (only_sevens_off len _ (dLengths i)) p hp)

end BHPT.PathCase.StageG.CPanel
