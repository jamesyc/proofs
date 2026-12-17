module
public import BHPT.PathCLaunchTogether

@[expose] public section

/-! Pull the exact C sweep caps out of the physical consecutive bill
lists, without appealing to a second successful routing or to a
hypothetical new split of the original addresses. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem bill_census (S : Sweep I) (test : Nat→Fin m→Bool) :
    (S.bills.filter (fun p=>test p.job.length p.job.guest)).length =
    (S.before.filter (fun a=>test (lengthAt a) a.1)).length := by
  let gate : CWork I→Bool := fun p=>test p.length p.guest
  have h := (S.jobs.filter gate).length_eq
  have eq : (S.W.filter gate).length=(S.before.filter (fun a=>test (lengthAt a) a.1)).length := by
    unfold Sweep.before
    rw [List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro p hp
    change test p.length p.guest = test (lengthAt (S.labels.owner p)) (S.labels.owner p).1
    rw [S.labels.length p hp,S.labels.row p hp]
    rfl
  exact (by simpa only [List.filter_map,List.length_map,gate,Function.comp_def] using h.trans eq)

theorem sweep_seven_bills {X : List (CropAddress C)} (before : T.before=S.before++X)
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (len : ∀ a∈X,lengthAt a=7) : ∀ p∈P,p.job.length=7 := by
  let test : Nat→Fin m→Bool := fun n _=>n != 7
  have eq (U : Sweep I) := bill_census U test
  have eqX : X.filter (fun a=>test (lengthAt a) a.1)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [test,len a ha]
  have ct := eq T
  rw [bills,before,List.filter_append,List.filter_append,List.length_append,List.length_append,eqX,List.length_nil,Nat.add_zero,
    List.filter_map,List.length_map,eq S] at ct
  have zero : (P.filter (fun p=>test p.job.length p.job.guest)).length=0 := by
    change (S.before.filter (fun a=>test (lengthAt a) a.1)).length+
      (P.filter (fun p=>test p.job.length p.job.guest)).length =
      (S.before.filter (fun a=>test (lengthAt a) a.1)).length at ct
    omega
  intro p hp
  by_cases h : p.job.length=7
  · exact h
  · have yes : test p.job.length p.job.guest=true := by simp [test,h]
    have forbidden : p∈P.filter (fun p=>test p.job.length p.job.guest) :=
      List.mem_filter.mpr ⟨hp,yes⟩
    rw [List.length_eq_zero_iff.mp zero] at forbidden
    exact False.elim (List.not_mem_nil forbidden)

theorem sweep_next_guests {X : List (CropAddress C)} (before : T.before=S.before++X)
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (i : Fin m) :
    (P.filter (fun p=>p.job.guest==i)).length=X.countP (fun a=>a.1==i) := by
  let test : Nat→Fin m→Bool := fun _ x=>x==i
  have t := bill_census T test
  rw [bills,before,List.filter_append,List.length_append,List.filter_map,List.length_map,
    bill_census S test,List.filter_append,List.length_append] at t
  rw [List.countP_eq_length_filter]
  change _+_=_+_ at t
  exact Nat.add_left_cancel t

theorem caps_of_real_payment {X : List (CropAddress C)} (before : T.before=S.before++X)
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (len : ∀ a∈X,lengthAt a=7) {r : Nat}
    (oldHost : ∀ x,x≠L.special → column (visits (Work.entries S.bills)) x≤2*r)
    (newHost : ∀ x,column (visits (Work.entries P)) x≤2*r)
    (origLen : ∀ a : CropAddress C,lengthAt a≤11)
    (oldGuest : ∀ i,column (S.before.map Sigma.fst) i≤1)
    (newGuest : ∀ i,X.countP (fun a=>a.1==i)≤r)
    (total : S.before.length+X.length≤2*hostOrder b) :
    SweepCaps T L (2*r) := by
  have card (U : Sweep I) : U.bills.length=U.before.length := by
    simpa only [Sweep.before,List.length_map] using U.jobs.length_eq
  have newCard : P.length=X.length := by
    have k := card T
    rw [before,bills,List.length_append,List.length_map,card S,List.length_append] at k
    omega
  refine caps_of_chronology P bills oldHost (fun x _=>newHost x) (by omega)
    (fun p hp=>?_ ) (fun p hp=>by rw [sweep_seven_bills before P bills len p hp]; decide)
    (fun i=>?_) (fun i=>?_) (by rw [card S,newCard]; exact total)
  · rw [S.labels.length _ (S.listed hp)]
    exact origLen _
  · have h := bill_census S (fun _ a=>a==i)
    have count := oldGuest i
    rw [column,List.countP_map,List.countP_eq_length_filter] at count
    exact Nat.le_trans (Nat.le_of_eq h) count
  · rw [sweep_next_guests before P bills i]
    have k := newGuest i
    omega

end BHPT.PathCase.StageG.CPanel
