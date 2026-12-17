module
public import BHPT.SmallCoreExceptionalCellRoster
public import BHPT.SmallCoreExceptionalSelectedFinish
public import BHPT.SmallCoreAssistedPeel

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

/-- Actual independent original tip piles remaining after the maximal
peel; the class test (heavy/light) does not alter their incidence
proof or the positive stock. -/
structure EligibleSource (T : Tree) (n b K q : Nat) where
  root : Fin T.order
  roster : List (Fin T.order)
  distinct : roster.Nodup
  core : roster⊆T.coreLabels
  independent : ∀ u∈roster,∀ v∈roster,¬T.graph.Adj u v
  bounds : ∀ u∈roster,K≤tipCount T u ∧ tipCount T u<q ∧
    n*T.coreGraph.degree u≤100*b*tipCount T u
  weight : n≤10*mass roster (tipCount T)

/-- Build the original common class on the larger remainder directly
from the still-unpeeled real tree and its exact pile cap. -/
theorem eligible_after_peel {F : Fin w→Tree} {P E Z : List (Fin w)} {D : List (Edge w)}
    (R : PeelRun F P E Z D) {x : Fin w} (hx : x∈Z) (n b K : Nat)
    (large : 2≤(F x).size) (size : n≤2*(F x).size) (pos : 0<b)
    (core : (F x).coreLabels.length≤b) (edges : (F x).coreGraph.edges.length≤b)
    (tiny : 100*b≤n) (Ktiny : 100*(K*b)≤n)
    (classify : Fin (F x).order→Bool) :
    ∃ S : EligibleSource (F x) n b K (Z.length+P.length),
      ∃ c : Bool,∀ u∈S.roster,classify u=c := by
  let root : Fin (F x).order := ⟨0,(F x).nonempty⟩
  obtain ⟨L,nd,sub,ind,weights,⟨c,e⟩,stock⟩ := eligible_independent (F x) root n b K
    (Z.length+P.length) large size pos core edges tiny Ktiny (fun u _ => R.closed x hx u) classify
  exact ⟨⟨root,L,nd,sub,ind,weights,stock⟩,c,e⟩

namespace EligibleSource
variable {T : Tree} {n b K q : Nat} (U : EligibleSource T n b K q)
open Classical

inductive AuxiliaryCase (p J : Nat) where
  | single (u : Fin T.order) (member : u∈U.roster) (supply : p≤tipCount T u)
  | cyclic (A : List (Fin T.order)) (len : A.length=J) (nd : A.Nodup)
      (src : A⊆U.roster) (supply : ∀ u∈A,p≤J*tipCount T u)
      (small : ∀ u∈U.roster,tipCount T u<p)
  | spread (small : ∀ u∈U.roster,tipCount T u<p)
      (rare : (U.roster.filter (fun u => decide (p≤J*tipCount T u))).length<J)

/-- The raw auxiliary selection is exhaustive on actual original
vertices. A cyclic list consists of J different piles of integral
capacity at least p/J; the spread class really has fewer than J such
piles. -/
theorem choose_auxiliary_case (p J : Nat) : Nonempty (U.AuxiliaryCase p J) := by
  by_cases wide : ∃ u∈U.roster,p≤tipCount T u
  · obtain ⟨u,h,k⟩ := wide
    exact ⟨.single u h k⟩
  have small : ∀ u∈U.roster,tipCount T u<p :=
    fun u h => Nat.lt_of_not_ge (fun e => wide ⟨u,h,e⟩)
  let S := U.roster.filter (fun u => decide (p≤J*tipCount T u))
  by_cases plenty : J≤S.length
  · let A := S.take J
    have len : A.length=J := by simp [A,Nat.min_eq_left plenty]
    have sub (u : Fin T.order) (h : u∈A) := List.mem_filter.mp (List.mem_of_mem_take h)
    exact ⟨.cyclic A len ((U.distinct.filter _).take) (fun u h => (sub u h).1)
      (fun u h => of_decide_eq_true (sub u h).2) small⟩
  · exact ⟨.spread small (Nat.lt_of_not_ge plenty)⟩

private theorem weight_perm {α : Type} {A B : List α} (h : A.Perm B) (f : α→Nat) :
    mass A f=mass B f := (h.map f).sum_nat

/-- Native spread prefixes and the subsequent selected K_Z sites.
The first weight-p sample is a literal prefix of the weight-100p
auxiliary list, and the weight-10000m selected sites come strictly
after them. Even deleting all skipped large sites costs at most Jp. -/
theorem spread_selected_prefix_sharp (p J m : Nat)
    (small : ∀ u∈U.roster,tipCount T u<p)
    (rare : (U.roster.filter (fun u => decide (p≤J*tipCount T u))).length<J)
    (stock : 10*(J*p+(101*p+10000*m))≤n) :
    ∃ samp extra selected tail,
      orderedForest T U.root (U.roster.filter (fun u => decide (J*tipCount T u<p)))=
        samp++(extra++(selected++tail)) ∧
      p≤mass samp (tipCount T) ∧ mass samp (tipCount T)≤p+p/J ∧
      100*p≤mass (samp++extra) (tipCount T) ∧ mass (samp++extra) (tipCount T)≤100*p+p/J ∧
      10000*m≤mass selected (tipCount T) ∧ mass selected (tipCount T)≤10000*m+q ∧
      (samp++(extra++selected)).Nodup ∧
      (∀ u∈samp++extra,J*tipCount T u<p) := by
  let w := tipCount T
  let bad := fun u : Fin T.order => decide (p≤J*w u)
  let big := U.roster.filter bad
  let tiny := U.roster.filter (fun u => decide (J*w u<p))
  let L := orderedForest T U.root tiny
  have rare0 : big.length≤J := Nat.le_of_lt rare
  have bigMass : mass big w≤J*p := by
    have s := DegreeLedger.sum_map_le big w (fun _ => p) (fun u h =>
      Nat.le_of_lt (small u (List.mem_filter.mp h).1))
    change mass big w≤mass big (fun _ => p) at s
    rw [mass_const] at s
    exact Nat.le_trans (Nat.le_trans s (Nat.mul_le_mul_left p rare0)) (Nat.le_of_eq (Nat.mul_comm p J))
  have tinyFilter : tiny=U.roster.filter (fun u => !bad u) := by
    unfold tiny; apply List.filter_congr
    intro u _
    by_cases h : p≤J*w u
    · have nn : ¬J*w u<p := Nat.not_lt_of_ge h
      simp [bad,h,nn]
    · have nn := Nat.lt_of_not_ge h
      simp [bad,h,nn]
  have pEq := weight_perm (List.filter_append_perm bad U.roster) w
  rw [←tinyFilter,mass_append_exact] at pEq
  change mass big w+mass tiny w=mass U.roster w at pEq
  have total := U.weight
  change n≤10*mass U.roster w at total
  have all : 101*p+10000*m≤mass L w := by
    have z : mass L w=mass tiny w := weight_perm (orderedForest_perm T U.root tiny) w
    omega
  have Orig : L⊆U.roster := fun u h =>
    (List.mem_filter.mp ((orderedForest_perm T U.root tiny).mem_iff.mp h)).1
  have J0 : 0<J := by omega
  have cap : p/J≤p := Nat.div_le_self _ _
  have each (u : Fin T.order) (h : u∈L) : w u≤p/J := by
    apply (Nat.le_div_iff_mul_le J0).mpr
    have e := of_decide_eq_true (List.mem_filter.mp ((orderedForest_perm T U.root tiny).mem_iff.mp h)).2
    change J*w u<p at e
    rw [Nat.mul_comm]
    exact Nat.le_of_lt e
  obtain ⟨A,B,cut,a₁,a₂⟩ := crossing_prefix L w (100*p) (p/J) (by omega) each
  have aSub : A⊆L := fun _ h => cut.symm ▸ List.mem_append_left B h
  obtain ⟨samp,more,s,m₁,m₂⟩ := crossing_prefix A w p (p/J) (by omega)
    (fun u h => each u (aSub h))
  have enoughB : 10000*m≤mass B w := by
    rw [cut,mass_append_exact] at all
    omega
  have bb (u : Fin T.order) (h : u∈B) : w u≤q :=
    Nat.le_of_lt (U.bounds u (Orig (cut.symm ▸ List.mem_append_right A h))).2.1
  obtain ⟨sel,tail,sc,sl,sh⟩ := crossing_prefix B w (10000*m) q enoughB bb
  have line : L=samp++(more++(sel++tail)) := by simp only [cut,s,sc,List.append_assoc]
  have join : L=(samp++(more++sel))++tail := by rw [line,List.append_assoc,List.append_assoc]
  have lND : L.Nodup := (orderedForest_perm T U.root tiny).nodup_iff.mpr (U.distinct.filter _)
  have nd := (List.nodup_append.mp (join ▸ lND)).1
  have lit : ∀ u∈samp++more,J*w u<p := by
    intro u h
    have mem : u∈A := s.symm ▸ h
    exact of_decide_eq_true (List.mem_filter.mp ((orderedForest_perm T U.root tiny).mem_iff.mp (aSub mem))).2
  exact ⟨samp,more,sel,tail,line,m₁,m₂,s ▸ a₁,s ▸ a₂,
    sl,sh,nd,lit⟩

/-- Native spread prefixes and the subsequent selected K_Z sites.
The first weight-p sample is a literal prefix of the weight-100p
auxiliary list, and the weight-10000m selected sites come strictly
after them. Even deleting all skipped large sites costs at most Jp. -/
theorem spread_selected_prefix (p J m : Nat)
    (small : ∀ u∈U.roster,tipCount T u<p)
    (rare : (U.roster.filter (fun u => decide (p≤J*tipCount T u))).length<J)
    (stock : 10*(J*p+(101*p+10000*m))≤n) :
    ∃ samp extra selected tail,
      orderedForest T U.root (U.roster.filter (fun u => decide (J*tipCount T u<p)))=
        samp++(extra++(selected++tail)) ∧
      p≤mass samp (tipCount T) ∧ mass samp (tipCount T)≤2*p ∧
      100*p≤mass (samp++extra) (tipCount T) ∧ mass (samp++extra) (tipCount T)≤101*p ∧
      10000*m≤mass selected (tipCount T) ∧ mass selected (tipCount T)≤10000*m+q ∧
      (samp++(extra++selected)).Nodup ∧
      (∀ u∈samp++extra,J*tipCount T u<p) := by
  obtain ⟨s,e,a,t,eq,h₁,h₂,b₁,b₂,c₁,c₂,nd,light⟩ :=
    U.spread_selected_prefix_sharp p J m small rare stock
  have cap := Nat.div_le_self p J
  exact ⟨s,e,a,t,eq,h₁,by omega,b₁,by omega,c₁,c₂,nd,light⟩

end EligibleSource
end BHPT.SmallCore.ExceptionalSelected
