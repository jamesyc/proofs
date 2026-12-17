module
public import BHPT.SmallCoreExceptionalActualMenu
public import BHPT.SmallCoreAssistedPeelNative

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

namespace AuxMenu
variable {F : Fin w→Tree} {Z : List (Fin w)} {n b K q p J : Nat}
  (M : AuxMenu F Z n b K q p J)

/-- A single route comes from the fixed original auxiliary selection;
the original root and later same-class selected list are jointly
retained. The chosen auxiliary root is not re-used as a selected site. -/
theorem single_with_selected {x : Fin w} (hx : x∈M.labelList .single)
    (H z : Nat) (stock : 10*(q+H*z)≤n) :
    ∃ u∈(M.original x ((M.in_group x .single).mp hx).1).roster,
      p≤tipCount (F x) u ∧
      ∃ L : List (Fin (F x).order),
        L⊆(M.original x ((M.in_group x .single).mp hx).1).roster ∧ L.Nodup ∧ u∉L ∧
        H*z≤mass L (tipCount (F x)) ∧ mass L (tipCount (F x))≤H*z+q := by
  let hZ := ((M.in_group x .single).mp hx).1
  let S := M.original x hZ
  have kind : (M.selection x hZ).kind=.single :=
    (M.kind_at x hZ).symm.trans ((M.in_group x .single).mp hx).2
  cases ch : M.selection x hZ with
  | single u hu cap =>
    let A := S.roster.erase u
    let tip := tipCount (F x)
    let L := orderedForest (F x) S.root A
    have sub : L⊆S.roster := fun _ hm =>
      List.erase_subset ((orderedForest_perm (F x) S.root A).mem_iff.mp hm)
    have nd : L.Nodup := (orderedForest_perm (F x) S.root A).nodup_iff.mpr (S.distinct.erase _)
    have off : u∉L := fun h => S.distinct.not_mem_erase ((orderedForest_perm (F x) S.root A).mem_iff.mp h)
    have eq : (u::A).Perm S.roster := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨S.distinct.not_mem_erase,S.distinct.erase _⟩) S.distinct).mpr
      intro v
      rw [List.mem_cons,S.distinct.mem_erase_iff]
      exact ⟨fun v => v.elim (fun eq => eq.symm ▸ hu) And.right,
        fun h => by by_cases eq : v=u; exact Or.inl eq; exact Or.inr ⟨eq,h⟩⟩
    have bill : tip u+mass L tip=mass S.roster tip := by
      have g := ((orderedForest_perm (F x) S.root A).cons u).trans eq
      exact (g.map tip).sum_nat
    have count : H*z≤mass L tip := by
      have w := S.weight
      have b := (S.bounds u hu).2.1
      change n≤10*mass S.roster tip at w
      change tip u<q at b
      omega
    obtain ⟨selected,tail,split,lo,hi⟩ := crossing_prefix L tip (H*z) q count
      (fun j jm => Nat.le_of_lt (S.bounds j (sub jm)).2.1)
    have subL : selected⊆L := fun _ hm => split.symm ▸ List.mem_append_left _ hm
    refine ⟨u,hu,cap,selected,(fun _ hm => sub (subL hm)),
      (List.nodup_append.mp (split ▸ nd)).1,fun h => off (subL h),lo,hi⟩
  | cyclic l le nd s sp sm => rw [ch] at kind; cases kind
  | spread sm rare => rw [ch] at kind; cases kind

end AuxMenu
end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem EarlyRun.pay_single_auxiliary
    {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)
    {x : Fin (m+1+p)} (hx : x∈M.labelList .single)
    (zone : (x::Z.exceptionPassive)⊆Z.outerLabels)
    (nd : Z.exceptionPassive.Nodup) (apart : x∉Z.exceptionPassive)
    {E : List (Edge (m+1+p))} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (available : ∀ e∈Z.internalDebits++E,endpoint e x→
      ¬∃ y∈Z.exceptionPassive,endpoint e y)
    (stock : 10*(q+10000*U.length)≤n) :
    ∃ S : PeelStar (A x) x Z.exceptionPassive,
    ∃ L : List (Fin (A x).order),
    ∃ next : List (Edge (m+1+p)),
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧ next.Perm (E++S.paid) ∧
      S.root∈(M.original x ((M.in_group x .single).mp hx).1).roster ∧
      L⊆(M.original x ((M.in_group x .single).mp hx).1).roster ∧ L.Nodup ∧ S.root∉L ∧
      10000*U.length≤mass L (DiffuseOwner.tipCount (A x)) ∧
      mass L (DiffuseOwner.tipCount (A x))≤10000*U.length+q := by
  obtain ⟨u,hu,cap,L,ls,ln,apartU,lower,upper⟩ := M.single_with_selected hx 10000 U.length stock
  have len : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  obtain ⟨S,eq⟩ := realizePeelStar (A x) u x Z.exceptionPassive nd apart (len.symm ▸ cap)
  have identified := S.original_edges_exact apart
  have fresh : S.embed.payment (fun _ => true)⊆
      (debitForest Z.hostGraph (Z.internalDebits++E)).edges := by
    intro e h
    obtain ⟨owner,head⟩ := S.atOwner e (identified.mem_iff.mp h)
    exact mem_debitForest.mpr ⟨Edge.mem_complete _,fun hm => available e hm owner head⟩
  let embed := S.embed.rehostPaid fresh
  have footprint : Z.EarlyFootprint (S.root::S.tips) embed.image := by
    refine .outer (fun v h => ?_)
    change S.embed.image v∈Z.outerLabels
    rcases List.mem_cons.mp h with rfl|hv
    · exact S.placed.symm ▸ zone List.mem_cons_self
    · exact zone (List.mem_cons_of_mem _ (S.tip_image v hv))
  let next := E++embed.payment (fun _ => true)
  have new : Z.EarlyRun Z.hostGraph Z.internalDebits next := .add _ run _ _ embed _ footprint
  exact ⟨S,L,next,⟨new⟩,identified.append_left E,eq.symm ▸ hu,ls,ln,eq.symm ▸ apartU,lower,upper⟩

end BHPT.SmallCore.Regular.Layout
