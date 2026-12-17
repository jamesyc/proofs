module
public import BHPT.SmallCoreExceptionalLargeClosure
public import BHPT.SmallCoreExceptionalAuxRoster

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

variable {T : Tree} {n b K q : Nat} (U : EligibleSource T n b K q)

/-- Original large-assisted source data: one native outside site,
two guards, native parent-first center prefix, and new selected
sites after the prefix. All are drawn from the same original
independent class, not from successively resampled classes. -/
structure LargeAssistedSource (p m : Nat) where
  outside : Fin T.order
  main : ClosedSource T p K n b
  selected : List (Fin T.order)
  source : (outside::main.g₀::main.g₁::(main.centers++selected))⊆U.roster
  distinct : (outside::main.g₀::main.g₁::(main.centers++selected)).Nodup
  outsideStock : K≤tipCount T outside ∧ tipCount T outside<p
  selectedWeight : 10000*m≤mass selected (tipCount T) ∧ mass selected (tipCount T)≤10000*m+q
  order : (main.centers++selected).Pairwise
    (fun a b => T.graph.depth main.root a≤T.graph.depth main.root b)

set_option maxRecDepth 4000 in
/-- Construct the large-assisted source, including the genuine
outside leaf and the distinct later K_Z roster. The input below-p
cap is exactly the observed failure of the single auxiliary case. -/
theorem large_assisted_source (p m : Nat) (p0 : 2000≤p) (K0 : 2≤K)
    (small : ∀ u∈U.roster,tipCount T u<p)
    (stock : 10*(3000001*p+10000*m)≤n) : Nonempty (LargeAssistedSource U p m) := by
  let w := tipCount T
  have wt := U.weight
  change n≤10*mass U.roster w at wt
  have non : U.roster≠[] := by
    intro h
    rw [h] at wt
    change n≤0 at wt
    omega
  obtain ⟨o,om⟩ := List.exists_mem_of_ne_nil U.roster non
  let tail := U.roster.erase o
  have tailND := U.distinct.erase o
  have partition : (o::tail).Perm U.roster := by
    exact ((List.perm_ext_iff_of_nodup
      (List.nodup_cons.mpr ⟨U.distinct.not_mem_erase,tailND⟩) U.distinct).mpr (by
        intro u; rw [List.mem_cons,U.distinct.mem_erase_iff]
        constructor
        · rintro (rfl|⟨_,h⟩)
          · exact om
          · exact h
        · intro h
          by_cases eq : u=o
          · exact .inl eq
          · exact .inr ⟨eq,h⟩))
  have join := (partition.map w).sum_nat
  change w o+mass tail w=mass U.roster w at join
  have oCap := small o om
  change w o<p at oCap
  have room : 2000002*p≤mass tail w := by omega
  have tailSub : tail⊆U.roster := fun _ h => List.erase_subset h
  obtain ⟨g₀,g₁,A,B,D,perm,cut,_,best,g₂,gOrder,enough,raw,count⟩ :=
    source_center_prefix T U.root tail w p K p0 K0 tailND
      (fun u um => ⟨(U.bounds u (tailSub um)).1,Nat.le_of_lt (small u (tailSub um))⟩) room
  let L := orderedForest T U.root D
  have cEq : L=A++B := cut
  have Lperm : L.Perm D := orderedForest_perm T U.root D
  have full : (o::g₀::g₁::L).Perm U.roster :=
    (Lperm.cons g₁ |>.cons g₀ |>.cons o).trans ((perm.cons o).trans partition)
  have fullSum := (full.map w).sum_nat
  rw [show L=A++B from cut] at fullSum
  change w o+(w g₀+(w g₁+mass (A++B) w))=mass U.roster w at fullSum
  rw [mass_append_exact] at fullSum
  have raw' : w g₀+(w g₁+mass A w)≤3000000*p := raw
  have avail : 10000*m≤mass B w := by omega
  have Bsub : B⊆U.roster := fun u um => full.mem_iff.mp
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (show u∈L from cEq.symm ▸ List.mem_append_right A um))))
  obtain ⟨S,more,sc,weight,upper⟩ := crossing_prefix B w (10000*m) q avail
    (fun u um => Nat.le_of_lt (U.bounds u (Bsub um)).2.1)
  have all : (o::g₀::g₁::(A++S))++more = o::g₀::g₁::L := by
    rw [show L=A++B from cut,sc]
    simp [List.append_assoc]
  have allSub : (o::g₀::g₁::(A++S))⊆U.roster :=
    fun u um => full.mem_iff.mp (all ▸ List.mem_append_left more um)
  have dND : (o::g₀::g₁::(A++S)).Nodup :=
    (List.nodup_append.mp (all.symm ▸ full.nodup_iff.mpr U.distinct)).1
  have pre : (g₀::g₁::A).Sublist (o::g₀::g₁::(A++S)) :=
    ((List.sublist_append_left A S).cons_cons g₁ |>.cons_cons g₀).cons _
  have rawBounds (u : Fin T.order) (um : u∈g₀::g₁::A) :
      K≤w u ∧ w u<p ∧ n*T.coreGraph.degree u≤100*b*w u :=
    let h := allSub (pre.subset um)
    ⟨(U.bounds u h).1,small u h,(U.bounds u h).2.2⟩
  let X : ClosedSource T p K n b :=
    ⟨U.root,g₀,g₁,A,dND.sublist pre,fun _ h => U.core (allSub (pre.subset h)),
      fun _ up _ vp => U.independent _ (allSub (pre.subset up)) _ (allSub (pre.subset vp)),
      rawBounds,best,g₂,gOrder,enough,raw,count⟩
  have ordered : L.Pairwise (fun a b => T.graph.depth U.root a≤T.graph.depth U.root b) :=
    orderedForest_ordered T U.root D
  have eq : L=(A++S)++more := by rw [show L=A++B from cut,sc,List.append_assoc]
  have prefixOrder := (List.pairwise_append.mp (eq ▸ ordered)).1
  exact ⟨⟨o,X,S,allSub,dND,⟨(U.bounds o om).1,oCap⟩,⟨weight,upper⟩,prefixOrder⟩⟩

end BHPT.SmallCore.ExceptionalSelected
