module
public import BHPT.SmallCoreSelectedGuardInvoice
public import BHPT.SmallCoreSelectedInputFamily
public import BHPT.SmallCoreExceptionalDonorOriginal

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner Regular.Layout.SpreadMarch
variable {w : Nat}

/-- Scalar ledgers for the very same original intermediate embedding.
Each column is keyed by immutable original guest and physical site. -/
structure PrimitiveBill (w : Nat) where
  core : List (Edge w)
  leaves : List (Edge w)
  auxiliary : List (Fin w × Nat)
  donor : List (Fin w × Nat)
  incidences : List (Fin w × Nat)
  selectedChildren : List (Fin w × Nat)
  auxiliaryChildren : List (Fin w × Nat)
  coreDegrees : List (Fin w × Nat)

def PrimitiveBill.all (U : PrimitiveBill w) : List (Edge w) := U.core++U.leaves

/-- Tables measured at the very same installed original donor vertices.
No physical location or candidate row is sampled by this helper. -/
noncomputable def PrimitiveBill.fromDate {T : Tree} {H : Graph w}
    {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    (D : HeavyOriginalDate T H old f) (leaves : List (Edge w)) : PrimitiveBill w :=
  let quote := fun c => D.donors.map (fun u=>(f.image u,c u))
  ⟨f.payment (fun _=>true),leaves,
    D.aux.map (fun u=>(f.image u,tipCount T u)),
    quote (tipCount T),quote (DonorMeters.incidenceCost T (D.selected++D.aux)),
    quote (childFee T D.root D.selected),quote (childFee T D.root D.aux),
    quote T.coreGraph.degree⟩

namespace NativeSelectedInput
variable {T : Tree} {n b K q m : Nat} {H : Graph w} {U : EligibleSource T n b K q}
    (S : NativeSelectedInput (m:=m) U H)

noncomputable def primitive : PrimitiveBill w := PrimitiveBill.fromDate S.date S.earlier.bill

end NativeSelectedInput

theorem primitive_interleave (L : List (PrimitiveBill w)) :
    ((L.flatMap PrimitiveBill.core)++L.flatMap PrimitiveBill.leaves).Perm (L.flatMap PrimitiveBill.all) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,PrimitiveBill.all]
    have move := ((List.perm_append_comm (l₁:=L.flatMap PrimitiveBill.core) (l₂:=a.leaves)).append_right
      (L.flatMap PrimitiveBill.leaves)).append_left a.core
    have next := (ih.append_left a.leaves).append_left a.core
    simp only [List.append_assoc] at move next ⊢
    exact move.trans next

/-- Reindex the physical bill by original guest name, not by source
list order. The named union initializes one real predecessor ledger. -/
theorem primitive_reindex {α : Type} (L : List (α×PrimitiveBill w)) (I : List α)
    (selected : α→PrimitiveBill w) (cover : (L.map Prod.fst).Perm I)
    (same : ∀ r∈L,r.2=selected r.1) :
    (L.flatMap (fun r=>r.2.all)).Perm (I.flatMap (fun i=>(selected i).all)) := by
  have eq := List.map_congr_left (l:=L) (fun r rm=>congrArg PrimitiveBill.all (same r rm))
  rw [List.flatMap_def,eq]
  simpa only [List.flatMap_def,List.map_map,Function.comp_def] using (cover.map (fun i=>(selected i).all)).flatten

end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)

namespace SingleHistory
def originalBills : {L : List (Fin (m+1+p))}→{E : List (Edge (m+1+p))} →
    Z.SingleHistory M L E → List (Fin (m+1+p)×PrimitiveBill (m+1+p))
  | _,_,.nil => []
  | _,_,.add (x:=x) _ s _ _ _ _ _ _ _ tail =>
    (x,⟨[],s.paid,[(s.embed.image s.root,tipCount (A x) s.root)],[],[],[],[],[]⟩)::originalBills tail

theorem originalBills_names {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory M L E) : (originalBills Z M S).map Prod.fst=L := by
  induction S with
  | nil => rfl
  | add _ _ _ _ _ _ _ _ _ _ ih => simp only [originalBills,List.map_cons,ih]

theorem originalBills_invoice {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory M L E) : (originalBills Z M S).flatMap (fun r=>r.2.all)=E := by
  induction S with
  | nil => rfl
  | add hx star kept root sub nd away lo hi tail ih =>
    change star.paid++(originalBills Z M tail).flatMap (fun r=>r.2.all)=_
    rw [ih]
end SingleHistory

end BHPT.SmallCore.Regular.Layout
