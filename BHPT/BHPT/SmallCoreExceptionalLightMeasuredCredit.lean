module
public import BHPT.SmallCoreExceptionalLightCredit
public import BHPT.SmallCoreExceptionalLightFamily
public import BHPT.SmallCoreExceptionalHeavyPhysicalGuard

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def LightWorld.carrier (S : Z.LightWorld (t:=t)) (oldPairs : HeavyPairBook t (Fin (m+1+p))) :
    Z.HeavyWorld t :=
  ⟨S.history,S.timeline,oldPairs,S.load Z,S.meter⟩

namespace HeavyDatedJob.LightChoice.Payment
open SpreadMarch
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
  {Q W qBan wBan : List (Fin (m+1+p))}
  {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

/-- The newly read head stock consists exactly of the selected
sources of this native original tree. No auxiliary ticket is repeated. -/
theorem new_head_credit (apart : ∀ y∈W,y∉Q) :
    prepay (B.newOriginal Z) Q (tipCount T)=J.originalSelected.map
      (fun u=>(B.original.last.frame.image u,tipCount T u)) := by
  unfold prepay
  rw [List.filter_map,←J.selectedExact]
  unfold sampled
  change ((J.todo.filter (fun e=>decide (B.original.last.frame.image e.1∈Q))).map
      Prod.fst).map _=((J.todo.filter Prod.snd).map Prod.fst).map _
  congr 2
  apply List.filter_congr
  intro e em
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    cases eq : e.2
    · have donor : e.1∈donorSites J.todo :=
        List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨em,by simp [eq]⟩,rfl⟩
      exact False.elim (apart _ (B.donors _ donor).1 h)
    · rfl
  · intro h
    have sel : e.1∈sampled J.todo := List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨em,h⟩,rfl⟩
    exact (B.centers _ (J.selectedExact ▸ sel)).1

theorem head_credit_split (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) :
    (prepay (B.creditAfter Z oldQ off).map Q (tipCount T)).Perm
      (J.originalSelected.map (fun u=>(B.original.last.frame.image u,tipCount T u))++
        prepay J.seed Q (tipCount T)) := by
  have all : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
    change (J.todo.reverse.map Prod.fst++J.old).Perm _
    exact ((List.reverse_perm _).map _).append_right _
  have eq := DonorMeters.prepay_original_append B.original.last.frame J.seed (B.newOriginal Z) Q
    (tipCount T) all B.original.last.kept (fun _ _=>rfl)
  change (prepay B.original.last.frame Q (tipCount T)).Perm _
  rwa [B.new_head_credit Z off] at eq

end HeavyDatedJob.LightChoice.Payment

namespace HeavyDateRoster.PhysicalGuard
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {C : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))}
  {oldQ : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
  {background : List (Edge (m+1+p))} {i : Fin t} {I : List (Fin t)} {S : Z.LightWorld (t:=t)}
  {oldPairs : HeavyPairBook t (Fin (m+1+p))}
  {qBan wBan : List (Fin (m+1+p))}
  {L : HeavyDatedJob.LightChoice Z (jobs Z A C i) S.history Q W qBan wBan}

theorem light_advance
    (before : PhysicalGuard Z A C Q W oldQ background (i::I) (S.carrier Z oldPairs))
    (fresh : i∉I) (off : ∀ x∈W,x∉Q) (B : L.Payment) :
    Nonempty (PhysicalGuard Z A C Q W oldQ background I
      ((S.advance Z (jobs Z A C) i B).carrier Z oldPairs)) := by
  exact replaceCredit Z A before fresh _ (B.creditAfter Z (oldQ i) off)
    _ _ B.paid (.refl _) (B.credit_debit_perm Z (oldQ i) off) (B.credit_charge_perm Z (oldQ i) off)

end HeavyDateRoster.PhysicalGuard
end BHPT.SmallCore.Regular.Layout
