module
public import BHPT.SmallCoreExceptionalSingleNative

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)

/-- The genuine original stars for a sequential group of single labels.
Core continuation keeps the original root and separate selected IDs. -/
inductive SingleHistory :
    List (Fin (m+1+p)) → List (Edge (m+1+p)) → Type
  | nil : SingleHistory [] []
  | add {x : Fin (m+1+p)} {tail : List (Fin (m+1+p))} {old : List (Edge (m+1+p))}
      (hx : x∈M.labelList .single) (S : PeelStar (A x) x Z.exceptionPassive)
      (kept : List (Fin (A x).order))
      (source : S.root∈(M.original x ((M.in_group x .single).mp hx).1).roster)
      (keptSub : kept⊆(M.original x ((M.in_group x .single).mp hx).1).roster)
      (keptND : kept.Nodup) (keptFresh : S.root∉kept)
      (lo : 10000*U.length≤mass kept (DiffuseOwner.tipCount (A x)))
      (hi : mass kept (DiffuseOwner.tipCount (A x))≤10000*U.length+q)
      (rest : SingleHistory tail old) :
      SingleHistory (x::tail) (S.paid++old)

theorem single_host_contact {L : List (Fin (m+1+p))}
    {E : List (Edge (m+1+p))} (S : Z.SingleHistory M L E) :
    ∀ e∈E,∃ x∈L,endpoint e x ∧ ∃ y∈Z.exceptionPassive,endpoint e y := by
  induction S with
  | nil => simp
  | @add x L E hx s kept source sub nd fresh lo hi next ih =>
    intro e h
    rcases List.mem_append.mp h with now|later
    · exact ⟨x,List.mem_cons_self,s.atOwner e now⟩
    · obtain ⟨u,um,contact⟩ := ih e later
      exact ⟨u,List.mem_cons_of_mem _ um,contact⟩

/-- Every original single label can be processed in order. The exact
native history includes all star receipts and preserves the still
unprocessed labels' contacts to the passive hosts. -/
theorem EarlyRun.pay_all_single_auxiliary
    (L : List (Fin (m+1+p))) (sub : L⊆M.labelList .single)
    (distinct : (L++Z.exceptionPassive).Nodup)
    (zone : (L++Z.exceptionPassive)⊆Z.outerLabels)
    {E : List (Edge (m+1+p))} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (initial : ∀ x∈L,∀ e∈Z.internalDebits++E,endpoint e x→
      ¬∃ y∈Z.exceptionPassive,endpoint e y)
    (stock : 10*(q+10000*U.length)≤n) :
    ∃ newly next : List (Edge (m+1+p)),
      Nonempty (Z.SingleHistory M L newly) ∧
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧ next.Perm (E++newly) := by
  induction L generalizing E with
  | nil => exact ⟨[],E,⟨.nil⟩,⟨run⟩,by simp⟩
  | cons x L ih =>
    have nd := List.nodup_cons.mp distinct
    have apart : x∉Z.exceptionPassive := fun h => nd.1 (List.mem_append_right _ h)
    have exND := (List.nodup_append.mp nd.2).2.1
    obtain ⟨S,V,now,⟨current⟩,names,src,sel,vnd,off,lo,hi⟩ :=
      run.pay_single_auxiliary Z M (sub List.mem_cons_self)
        (fun y h => zone ((List.mem_cons.mp h).elim (fun eq => List.mem_cons.mpr (.inl eq))
          (fun hr => List.mem_cons.mpr (.inr (List.mem_append_right _ hr)))))
        exND apart (initial x List.mem_cons_self) stock
    have clear (y : Fin (m+1+p)) (ym : y∈L) (e : Edge (m+1+p))
        (em : e∈Z.internalDebits++now) (hit : endpoint e y) :
        ¬∃ z∈Z.exceptionPassive,endpoint e z := by
      have spent := (names.append_left Z.internalDebits).mem_iff.mp em
      rw [←List.append_assoc] at spent
      rcases List.mem_append.mp spent with old|new
      · exact initial y (List.mem_cons_of_mem _ ym) e old hit
      · obtain ⟨ex,z,zp,ez⟩ := S.atOwner e new
        have nx : x≠y := fun a => nd.1 (a.symm ▸ List.mem_append_left _ ym)
        have ny : y≠z := fun a =>
          (List.nodup_append.mp nd.2).2.2 y ym z zp a
        have nz : x≠z := fun a => apart (a.symm ▸ zp)
        unfold endpoint at ex ez hit
        exact False.elim (by grind)
    obtain ⟨later,total,⟨history⟩,native,perm⟩ := ih
      (fun _ h => sub (List.mem_cons_of_mem _ h)) nd.2
      (fun _ h => zone (List.mem_cons_of_mem _ h)) current clear
    have both := perm.trans (names.append_right later)
    exact ⟨S.paid++later,total,⟨.add (sub List.mem_cons_self) S V src sel vnd off lo hi history⟩,
      native,by simpa only [List.append_assoc] using both⟩

end BHPT.SmallCore.Regular.Layout
