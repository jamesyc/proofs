module
public import BHPT.SmallCoreAssistedTickets

@[expose] public section

namespace BHPT.SmallCore.Assisted

def paysTest (center : α→γ) (ok : α→β→Prop) (stock : List α)
    (s : Test β) (r : List (α×β)) : Prop :=
  r.map Prod.snd=s.heads ∧ (∀ q∈r,q.1∈stock ∧ ok q.1 q.2) ∧
    match s with
    | .single _ => True
    | .pair _ _ => ∀ a∈r,∀ b∈r,a≠b→center a.1≠center b.1

inductive PaidTests (center : α→γ) (ok : α→β→Prop) (stock : List α) :
    List (Test β)→List (List (α×β))→Prop
  | nil : PaidTests center ok stock [] []
  | cons {s R l L} : paysTest center ok stock s l→PaidTests center ok stock R L→
      PaidTests center ok stock (s::R) (l::L)

namespace PaidTests
variable {center : α→γ} {ok : α→β→Prop} {stock : List α} {tests : List (Test β)}
  {R : List (List (α×β))}

theorem exact_heads (P : PaidTests center ok stock tests R) :
    R.flatten.map Prod.snd=tests.flatMap Test.heads := by
  induction P with
  | nil => rfl
  | cons here _ ih => simp [here.1,ih]

theorem legal (P : PaidTests center ok stock tests R) {t : α×β} (h : t∈R.flatten) :
    t.1∈stock ∧ ok t.1 t.2 := by
  induction P with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons here _ ih => exact (List.mem_append.mp h).elim (here.2.1 t) ih

theorem covers_pair (P : PaidTests center ok stock tests R) (s : Test β) (sm : s∈tests) :
    ∃ p∈R,paysTest center ok stock s p := by
  induction P with
  | nil => exact False.elim (List.not_mem_nil sm)
  | cons first rest ih =>
    rcases List.mem_cons.mp sm with eq|hm
    · subst s
      exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨p,pm,g⟩ := ih hm
      exact ⟨p,List.mem_cons_of_mem _ pm,g⟩
end PaidTests

/-- Finish all good tests after the bad-guard and compulsory payments.
The initial receipts contribute exactly their number of already
spent original tips; no fresh ticket is fabricated. -/
theorem good_tests_pay [DecidableEq α] [DecidableEq γ]
    (stock used : List α) (center : α→γ) (ok : α→β→Prop) (tests : List (Test β))
    (q : Nat) (stockND : stock.Nodup) (usedND : used.Nodup)
    (room : used.length+(tests.flatMap Test.heads).length≤q)
    (rich : ∀ s∈tests,3*q≤(common stock ok s).length)
    (cap : ∀ c,(stock.filter (fun a => decide (center a=c))).length≤q/1000) :
    ∃ R, PaidTests center ok stock tests R ∧ (R.flatten.map Prod.fst++used).Nodup := by
  induction tests generalizing used with
  | nil => exact ⟨[],.nil,usedND⟩
  | cons s A ih =>
    have size : used.length+s.heads.length≤q := by
      simp only [List.flatMap_cons,List.length_append] at room
      omega
    obtain ⟨X,hx,nd,xOk,pair⟩ :=
      choose_test stock used center ok s q stockND size (rich s List.mem_cons_self) cap
    have xSize := congrArg List.length hx
    simp only [List.length_map] at xSize
    obtain ⟨Y,yPay,yND⟩ := ih (X.map Prod.fst++used) (nd.mpr usedND) (by
      simp only [List.length_append,List.length_map,List.flatMap_cons] at room ⊢
      omega) (fun s h => rich s (List.mem_cons_of_mem _ h))
    have localPay : paysTest center ok stock s X := by
      refine ⟨hx,xOk,?_⟩
      cases s <;> exact pair
    refine ⟨X::Y,.cons localPay yPay,?_⟩
    simp only [List.flatten_cons,List.map_append]
    have perm := (List.perm_append_comm (l₁:=X.map Prod.fst)
      (l₂:=Y.flatten.map Prod.fst)).append_right used
    exact perm.nodup_iff.mpr (by simpa only [List.append_assoc] using yND)

end BHPT.SmallCore.Assisted
