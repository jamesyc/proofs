module
public import BHPT.SmallCoreHeavyPostEntry

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
open RegularGreedy
namespace Phases
variable (P : Phases A)

/-- Each entered ledger is on the original common chronology, with its
physical host and edge names retained all the way to the end. -/
def Actual (X : Ledger F 4) (e : Entry A) : Prop :=
  ∃ L K xs,P.all=L++e.step::K ∧ Trace A.layout .directed A.start L xs e.state ∧
    e.state.block.KeepsOriginal X.block ∧ e.state.block.Extends X.block

structure Finished (S : Ledger F 4) (L : List (Task F 1 4)) where
  dest : Ledger F 4
  hosts : List (Fin b)
  entered : List (Entry A)
  trace : Trace A.layout .directed S L hosts dest
  bill : entered.map Entry.step=L
  actual : ∀ e∈entered,P.Actual dest e
  legal : Legal (S.usage 3) (entered.map Entry.move)
  book : final (S.usage 3) (entered.map Entry.move)=dest.usage 3
  caps : A.Caps dest.usage
  cost : ∀ x,(dest.usage 3 x:Rat)≤4*exactMean F

theorem finish_aux (L : List (Task F 1 4)) (inside : L⊆P.stream false)
    {V : List (Task F 1 4)} {S : Ledger F 4} {xs : List (Fin b)}
    (cut : P.all=V++L) (tr : Trace A.layout .directed A.start V xs S)
    (caps : A.Caps S.usage) (cost : ∀ x,(S.usage 3 x:Rat)≤4*exactMean F) :
    Nonempty (P.Finished S L) := by
  induction L generalizing V S xs with
  | nil => exact ⟨⟨S,[],[],.done _,rfl,by simp,.done _,rfl,caps,cost⟩⟩
  | cons s L ih =>
    obtain ⟨i,u,_,rfl⟩ := (P.stream_iff false _).mp (inside List.mem_cons_self)
    let s := A.task false i u
    have ready' := P.next_ready false i u cut (by simp) tr caps cost
    have non : 0<(options A.layout .directed S s).length :=
      Nat.lt_of_lt_of_le (sample_denom_positive 1 (by decide) b A.b0) ready'.2
    obtain ⟨x,xm,least⟩ := finite_minimum _ non (S.usage 3)
    let e : Entry A := ⟨S,s,ready',⟨x,xm⟩,least⟩
    have one : Trace A.layout .directed S [s] [x] e.dest :=
      .step S s [] ready' ⟨x,xm⟩ [] e.dest (.done _)
    have sub : V⊆P.all := by rw [cut]; exact List.subset_append_left _ _
    have sm : e.step∈P.all := by rw [cut]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨H⟩ := ih (fun _ m => inside (List.mem_cons_of_mem _ m))
      (by rw [cut];simp [s]) (history_join tr one) (e.guard caps P sm)
      (e.after P sub sm tr cost)
    have join : Trace A.layout .directed S (s::L) (x::H.hosts) H.dest := history_join one H.trace
    refine ⟨⟨H.dest,x::H.hosts,e::H.entered,join,?_,?_,?_,?_,H.caps,H.cost⟩⟩
    · rw [List.map_cons,H.bill]
    · intro a am
      rcases List.mem_cons.mp am with eq | m
      · subst a
        exact ⟨V,L,xs,cut,tr,join.keeps_original,join.final_extends⟩
      · exact H.actual a m
    · exact .step _ _ _ xm least H.legal
    · exact H.book

theorem finish {X : Ledger F 4} {xs : List (Fin b)}
    (first : Trace A.layout .directed A.start (P.stream true) xs X)
    (caps : A.Caps X.usage) (cost : ∀ x,(X.usage 3 x:Rat)≤(11:Rat)/1000*exactMean F) :
    Nonempty (P.Finished X (P.stream false)) := by
  apply P.finish_aux _ (fun _ m => m) rfl first caps
  intro x
  have t:=A.t0
  have z:=cost x
  grind
end Phases
end BHPT.SmallCore.Heavy
