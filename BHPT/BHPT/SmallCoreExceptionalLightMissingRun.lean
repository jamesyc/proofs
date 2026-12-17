module
public import BHPT.SmallCoreExceptionalLightRootBill

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light RegularGreedy
open Regular.Layout.SpreadMarch HeavyDateRoster
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
  (pairs : HeavyPairBook t (Fin (m+1+p)))

/-- The actual missing light mass costs at most a full guest row on
each occupied head, plus the exact original rooted donor tariffs at
the final paid column. Both terms are charged on the same run. -/
theorem LightRun.missing_price (L : Z.LightRun (jobs Z A cols) Q W I S U)
    (plain : L.noQuestionBan Z (jobs Z A cols) Q W)
    (oldW : ∀ i∈I,∀ u∈(A.date i).donors,(A.image i).image u∈W)
    (split : ∀ y∈W,y∉Q) (incl : ∀ c,cols c⊆Q)
    (x : Fin (m+1+p)) (top : Nat)
    (price : ∀ i∈I,mass (jobs Z A cols i).originalSelected (tipCount (trees i))≤top) :
    L.missingInvoice Z (jobs Z A cols) x≤
      top*mass (L.completedRows Z pairs) (fun row=>completedOccup Z row x)+
      mass (targetsInto (Z.internalDebits++U.history) W x) (forestLoad (L.rootedBill Z) ·) := by
  classical
  induction L with
  | done => simp [LightRun.missingInvoice,LightRun.rootedBill,LightRun.completedRows,forestLoad,mass]
  | @step i I S U qBan wBan C B rest ih =>
    have qb : qBan=[] := plain.1
    have tp := plain.2
    subst qBan
    let J := jobs Z A cols i
    let f := B.original.last.frame
    let P := targetsInto (Z.internalDebits++U.history) W x
    let bill := prepay f W (childFee (trees i) J.root J.originalSelected)
    let occ := fun row : Σ i,CompletedRow Z A cols Q W i => completedOccup Z row x
    let head := CompletedRow.ofPostNative Z A (S.postNative Z (jobs Z A cols) pairs i B)
    have prev : S.history⊆U.history := by
      intro e em
      apply rest.paid_subset Z
      exact B.paid.mem_iff.mpr (List.mem_append_left _ em)
    have paid0 := Z.light_source_missed_price (A.date i) (fun u=>cols (A.kind i u)) B (oldW i List.mem_cons_self) split
      (fun u=>incl (A.kind i u)) x top (price i List.mem_cons_self)
      U.history prev (U.timeline.disjoint Z Z.internal_debits_nodup)
    change mass (B.missedSources Z x) (tipCount (trees i))≤
      (if x∈J.fullLive.map f.image then top else 0)+ mass P (forestLoad bill ·) at paid0
    have rest0 := ih tp (fun j h=>oldW j (List.mem_cons_of_mem _ h)) (fun j h=>price j (List.mem_cons_of_mem _ h))
    have eq : (if x∈J.fullLive.map f.image then top else 0)=top*occ ⟨i,head⟩ := by
      unfold occ completedOccup
      change _=top*(if x∈J.fullLive.map f.image then 1 else 0)
      split <;> simp
    rw [eq] at paid0
    change mass (B.missedSources Z x) (tipCount (trees i))+rest.missingInvoice Z (jobs Z A cols) x≤
      top*(occ ⟨i,head⟩+mass (rest.completedRows Z pairs) occ)+
       mass P (forestLoad (bill++rest.rootedBill Z) ·)
    have both : (forestLoad (bill++rest.rootedBill Z) ·)=(fun y=>forestLoad bill y+forestLoad (rest.rootedBill Z) y) := by
      funext y; exact mass_append_exact _ _ _
    rw [Nat.mul_add,both,mass_add]
    change _≤top*mass (rest.completedRows Z pairs) occ+mass P (forestLoad (rest.rootedBill Z) ·) at rest0
    let same := mass (B.missedSources Z x) (tipCount (trees i))
    let tail := rest.missingInvoice Z (jobs Z A cols) x
    let h₁ := top*occ ⟨i,head⟩
    let h₂ := top*mass (rest.completedRows Z pairs) occ
    let p₁ := mass P (forestLoad bill ·)
    let p₂ := mass P (forestLoad (rest.rootedBill Z) ·)
    change same≤h₁+p₁ at paid0
    change tail≤h₂+p₂ at rest0
    change same+tail≤h₁+h₂+(p₁+p₂)
    exact Nat.le_trans (Nat.add_le_add paid0 rest0) (Nat.le_of_eq (by ac_rfl))

end BHPT.SmallCore.Regular.Layout
