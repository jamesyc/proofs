module
public import BHPT.SmallCoreSelectedRouteQuotes

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread DiffuseOwner SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "Row" => (Fin N×PrimitiveBill N)

namespace InstalledQuote
/-- This is the entire old donor charge, including credits at
original installed sites, before any heavy or light selection. -/
structure Book (w : Nat) where
  meters : DonorMeters w
  degrees : List (Fin w×Nat)
  tips : List (Fin w×Nat)

def Book.empty : Book N := ⟨⟨[],[],[]⟩,[],[]⟩

def Book.append (B C : Book N) : Book N :=
  ⟨B.meters.append C.meters,B.degrees++C.degrees,B.tips++C.tips⟩

structure Book.Perm (B C : Book N) : Prop where
  incidences : B.meters.incidences.Perm C.meters.incidences
  selected : B.meters.selectedChildren.Perm C.meters.selectedChildren
  spread : B.meters.spreadChildren.Perm C.meters.spreadChildren
  degrees : B.degrees.Perm C.degrees
  tips : B.tips.Perm C.tips

theorem Book.Perm.append {B C D₁ E : Book N} (l : B.Perm C) (r : D₁.Perm E) :
    (B.append D₁).Perm (C.append E) :=
  ⟨l.incidences.append r.incidences,l.selected.append r.selected,l.spread.append r.spread,
    l.degrees.append r.degrees,l.tips.append r.tips⟩

theorem Book.Perm.trans {B C D₁ : Book N} (l : B.Perm C) (r : C.Perm D₁) : B.Perm D₁ :=
  ⟨l.incidences.trans r.incidences,l.selected.trans r.selected,l.spread.trans r.spread,
    l.degrees.trans r.degrees,l.tips.trans r.tips⟩

noncomputable def rows (L : List Row) : Book N :=
  ⟨⟨L.flatMap (fun r=>r.2.incidences),
    L.flatMap (fun r=>r.2.selectedChildren),
    L.flatMap (spreadQuote Z A)⟩,
    L.flatMap (fun r=>r.2.coreDegrees),L.flatMap (fun r=>r.2.donor)⟩

theorem rows_append (L C : List Row) :
    rows Z A (L++C)=(rows Z A L).append (rows Z A C) := by
  simp only [rows,Book.append,List.flatMap_append,DonorMeters.append]

theorem from_perm {L C : List Row} (h : L.Perm C) : (rows Z A L).Perm (rows Z A C) :=
  ⟨h.flatMap_right _,h.flatMap_right _,h.flatMap_right _,h.flatMap_right _,h.flatMap_right _⟩

theorem nil_right (B : Book N) : B.append Book.empty=B := by
  cases B with
  | mk M d t => cases M; simp [Book.append,Book.empty,DonorMeters.append]

def guarded (B : Z.AuxPrefixBook A.M A.pre A.peelPaid) : Book N :=
  ⟨B.donors,B.degrees,B.tips⟩

noncomputable def spread (Y : Z.SelectedPaidSpread A) : Book N :=
  ⟨Y.actual.meters Z A Y.program,Y.actual.forecast Z A Y.program,Y.actual.tipsDue Z A Y.program⟩

theorem from_guard (P : Z.LargePanelReceipt A.M) (origin : P.OriginalSources Z) :
    (rows Z A (P.primitiveLedger Z A)).Perm
      ⟨P.executed.donorBook,P.executed.degreeBook,P.executed.tipBill⟩ := by
  have h := P.guard_book_quotes Z A origin
  exact ⟨h.1,h.2.1,h.2.2.2.2,h.2.2.1,h.2.2.2.1⟩

theorem from_spread (Y : Z.SelectedPaidSpread A) (live : p≤20*(spreadLabels Z A).length) :
    (rows Z A (Y.primitiveLedger Z A)).Perm (spread Z A Y) := by
  have h := Y.spread_book_quotes Z A live
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem from_singles {L : List (Fin N)} {E : List (Edge N)} (S : Z.SingleHistory A.M L E) :
    (rows Z A (S.originalBills Z A.M)).Perm Book.empty := by
  have eq : rows Z A (S.originalBills Z A.M)=Book.empty := by
    induction S with
    | nil => rfl
    | add _ _ _ _ _ _ _ _ _ _ ih =>
      change rows Z A ([_]++_) = _
      rw [rows_append,ih,nil_right]
      change _ = Book.empty
      simp [rows,spreadQuote,Book.empty]
  exact eq.symm ▸ ⟨.nil,.nil,.nil,.nil,.nil⟩

theorem from_cyclic {E : List (Edge N)} {jp : 0<AuxiliaryJ} (C : Z.CyclicMenuReceipt A.M E jp) :
    (rows Z A (C.primitiveLedger Z A)).Perm Book.empty := by
  constructor
  · simp [rows,Book.empty,CyclicMenuReceipt.primitiveLedger,CyclicMenuReceipt.cyclicPrimitive]
  · simp [rows,Book.empty,CyclicMenuReceipt.primitiveLedger,CyclicMenuReceipt.cyclicPrimitive]
  · have z (i : Fin (cyclicSize A.M)) : spreadQuote Z A (cyclicAddress A.M i,C.cyclicPrimitive Z A i)=[] := by
      unfold spreadQuote
      split <;> rfl
    simpa [rows,Book.empty,CyclicMenuReceipt.primitiveLedger] using z
  · simp [rows,Book.empty,CyclicMenuReceipt.primitiveLedger,CyclicMenuReceipt.cyclicPrimitive]
  · simp [rows,Book.empty,CyclicMenuReceipt.primitiveLedger,CyclicMenuReceipt.cyclicPrimitive]

theorem from_nil : (rows Z A []).Perm Book.empty := ⟨.nil,.nil,.nil,.nil,.nil⟩

end InstalledQuote
end BHPT.SmallCore.Regular.Layout
