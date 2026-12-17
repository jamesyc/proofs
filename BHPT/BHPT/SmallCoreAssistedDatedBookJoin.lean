module
public import BHPT.SmallCoreAssistedLargeFinish

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.LargeStock.Run
open Assisted ExceptionalSelected Regular.Layout.SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)
  {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
  {B : Z.LargeStock M done jobs} {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}
  (S : Run Z M B last)

/-- The exact in-order rows and the accumulated prospective donor bills
are the same receipts. Only their list order differs. -/
theorem donor_book_from_dates :
    ((S.dates.flatMap (fun d=>(d.job.donorBill d.receipt.core W).incidences)).Perm
      S.donorBook.incidences) ∧
    ((S.dates.flatMap (fun d=>(d.job.donorBill d.receipt.core W).selectedChildren)).Perm
      S.donorBook.selectedChildren) ∧
    ((S.dates.flatMap (fun d=>(d.job.donorBill d.receipt.core W).spreadChildren)).Perm
      S.donorBook.spreadChildren) ∧
    ((S.dates.flatMap (fun d=>prepay d.receipt.core W (A d.job.id).coreGraph.degree)).Perm
      S.degreeBook) := by
  induction S with
  | finish => exact ⟨.nil,.nil,.nil,.nil⟩
  | add pre P next cores arcs _ tail ih =>
    simp only [dates,donorBook,degreeBook,List.flatMap_cons,DonorMeters.append]
    exact ⟨(ih.1.append_left _).trans List.perm_append_comm,
      (ih.2.1.append_left _).trans List.perm_append_comm,
      (ih.2.2.1.append_left _).trans List.perm_append_comm,
      (ih.2.2.2.append_left _).trans List.perm_append_comm⟩

/-- Exact original passive-column weights used to guard the real
assisted run. No placement or width is inferred from a bare cap. -/
theorem weight_book_from_dates :
    last.booked=B.booked++S.dates.flatMap (fun d=>d.job.source.weightBill d.receipt.core) := by
  induction S with
  | finish => simp [dates]
  | add pre payment next cores arcs booked tail ih =>
    rw [ih,booked]
    simp only [dates,List.flatMap_cons,List.append_assoc]

end BHPT.SmallCore.Regular.Layout.LargeStock.Run
