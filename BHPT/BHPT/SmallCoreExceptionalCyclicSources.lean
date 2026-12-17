module
public import BHPT.SmallCoreExceptionalNativeCutGroups
public import BHPT.SmallCoreExceptionalActualMenu

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

/-- Literal original cyclic auxiliary sites and disjoint selected K_Z
sites in the same original chosen (heavy/light) source class. -/
structure CyclicSites {T : Tree} {n b K q : Nat} (U : EligibleSource T n b K q) (J p m : Nat) where
  sites : Fin J→Fin T.order
  auxInjective : ∀ ⦃i j⦄,sites i=sites j→i=j
  selected : List (Fin T.order)
  source : ((List.finRange J).map sites++selected)⊆U.roster
  distinct : ((List.finRange J).map sites++selected).Nodup
  capacity : ∀ j,p≤J*tipCount T (sites j)
  selectedLower : 10000*m≤mass selected (tipCount T)
  selectedUpper : mass selected (tipCount T)≤10000*m+q

namespace AuxMenu
variable {F : Fin w→Tree} {Z : List (Fin w)} {n b K q p J : Nat} (M : AuxMenu F Z n b K q p J)

theorem cyclic_with_selected {x : Fin w} (hx : x∈M.labelList .cyclic)
    (stock : 10*(J*p+10000*Z.length)≤n) :
    Nonempty (CyclicSites (M.original x ((M.in_group x .cyclic).mp hx).1) J p Z.length) := by
  let hZ := ((M.in_group x .cyclic).mp hx).1
  let U := M.original x hZ
  have kind : (M.selection x hZ).kind=.cyclic :=
    (M.kind_at x hZ).symm.trans ((M.in_group x .cyclic).mp hx).2
  cases ch : M.selection x hZ with
  | single u hu cap => rw [ch] at kind; cases kind
  | spread small rare => rw [ch] at kind; cases kind
  | cyclic A len nd sub cap small =>
    let rest := Hall.without U.roster A
    let tip := tipCount (F x)
    have restND : rest.Nodup := U.distinct.filter _
    have perm : (A++rest).Perm U.roster := by
      have combine : (A++rest).Nodup := List.nodup_append.mpr ⟨nd,restND,fun x h y k eq =>
        (Hall.mem_without.mp k).2 (eq ▸ h)⟩
      apply (List.perm_ext_iff_of_nodup combine U.distinct).mpr
      intro u
      rw [List.mem_append,show u∈rest ↔ u∈U.roster ∧ u∉A from Hall.mem_without]
      exact ⟨fun h => h.elim (fun a => sub a) And.left,fun h =>
        by by_cases hA : u∈A; exact .inl hA; exact .inr ⟨h,hA⟩⟩
    have cost := DegreeLedger.sum_map_le A tip (fun _ => p) (fun u hm => Nat.le_of_lt (small u (sub hm)))
    change mass A tip≤mass A (fun _ => p) at cost
    rw [mass_const,len,Nat.mul_comm] at cost
    have total : mass A tip+mass rest tip=mass U.roster tip := by
      rw [←mass_append_exact]
      exact (perm.map tip).sum_nat
    have enough : 10000*Z.length≤mass rest tip := by
      have w := U.weight
      change n≤10*mass U.roster tip at w
      omega
    obtain ⟨S,left,eq,supply,upper⟩ := crossing_prefix rest tip (10000*Z.length) q enough
      (fun u h => Nat.le_of_lt (U.bounds u (Hall.mem_without.mp h).1).2.1)
    have subS : S⊆rest := fun _ h => eq.symm ▸ List.mem_append_left _ h
    have startND : (A++S).Nodup := by
      refine List.nodup_append.mpr ⟨nd,(List.nodup_append.mp (eq ▸ restND)).1,?_⟩
      intro i hi j hj eq
      exact (Hall.mem_without.mp (subS hj)).2 (eq ▸ hi)
    let srcAt (i : Fin J) := A.get (Fin.cast len.symm i)
    have ati : ∀ i,srcAt i∈A := fun i => List.get_mem _ _
    have id : (List.finRange J).map srcAt=A := by
      apply List.ext_getElem
      · simpa only [List.length_map,List.length_finRange] using len.symm
      · intro i h ha
        simp [srcAt,List.getElem_map]
    refine ⟨⟨srcAt,?_,S,?_,?_,fun j => cap _ (ati j),supply,upper⟩⟩
    · intro j k e
      apply Fin.ext
      exact nd.eq_of_getElem_eq (Fin.cast len.symm j).isLt (Fin.cast len.symm k).isLt e
    · rw [id]
      exact fun _ h => (List.mem_append.mp h).elim (fun h => sub h) (fun a => (Hall.mem_without.mp (subS a)).1)
    · simpa only [id] using startND

end AuxMenu
end BHPT.SmallCore.ExceptionalSelected
