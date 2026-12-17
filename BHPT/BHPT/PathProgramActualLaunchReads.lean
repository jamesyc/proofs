module
public import BHPT.PathProgramEndpointReadout
public import BHPT.PathProgramLaunchRoster
public import BHPT.PathProgramBMarket
public import BHPT.PathCLaunchReadout
public import BHPT.PathCStaticTransfer

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge Coins Nibble RawThin Engine ConditionalBanks
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "V" => (N:Rat)

def j1Seat (U : Orders c d h) (n : Nat) : Rat := ((U.slack n+10*U.long n:Nat):Rat)/(hostOrder n:Rat)

def endpointJ2 (i : Fin g) : Bool := decide (i∈A.rows.third)

theorem launch_group_sizes :
    A.rows.first.length≤N ∧ A.rows.second.length≤N ∧ A.rows.third.length≤N := by
  have s := A.keep.2.1
  have s' : U.rows n≤N := Nat.div_le_self _ _
  simp only [Groups.rows,List.length_append] at s
  omega

private theorem j2_roster_count (raw : Fin g→Fin N→Bool) (x y : Fin N) :
    (List.finRange g).countP (fun i=>(raw i x && raw i y) && A.endpointJ2 i) =
      A.rows.third.countP (fun i=>[x,y].all (raw i)) := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (A.thirdUnique.filter _)).mpr
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true_iff,endpointJ2,decide_eq_true_eq,
    List.all_cons,List.all_nil,Bool.and_true]
  exact and_comm

private theorem canonical_rate_modes {rate : Fin g→Rat}
    (rate_eq : ∀ i,rate i=(A.quota i:Rat)/(hostOrder n:Rat)) :
    (∀ i∈A.rows.first,rate i=j0Seat U n) ∧ (∀ i∈A.rows.second,rate i=j1Seat U n) ∧
    (∀ i∈A.rows.third,rate i=j2Seat U n) :=
  ⟨fun i m=>by rw [rate_eq,A.quota_first m];rfl, fun i m=>by rw [rate_eq,A.quota_second m];rfl,
    fun i m=>by rw [rate_eq,A.quota_third m];rfl⟩

variable {I : Exterior A.C n} {raw : Fin g→Fin (hostOrder n)→Bool} {ξ e : Rat}
    {rate : Fin g→Rat}
    (M : RawThin.BMarket I.residual raw A.rows.first A.rows.second A.rows.third (pathRatio U n) rate ξ)
    (E : EndpointReads A I raw (pathRatio U n) e)
    (rate_eq : ∀ i,rate i=(A.quota i:Rat)/(hostOrder n:Rat))
    {r : Nat} (scatter : ∀ x y : Fin (hostOrder n),x≠y→((allSevenPairs I).countP (pairTest x y))≤r)
local notation "G0" => (((2*U.rows n*U.middle n:Nat):Rat)/V)
local notation "G2" => (((2*U.rows n*U.short n:Nat):Rat)/V)

include M E rate_eq scatter in
theorem true_launch_reads (o : Fin N) {ν : Rat} (marg : ξ+1≤ν) (stat : ξ≤ν) (endp : e≤ν) :
    LaunchReads I o raw A.fOwner A.endpointJ2 (U.rows n) ν (pathRatio U n) (j2Seat U n) (j1Seat U n)
      G2 ((j2Seat U n)^2*(U.short n:Rat)) (G2*j2Seat U n) r := by
  have rates := A.canonical_rate_modes rate_eq
  have mrows : ∀ i, Marginal (oddPalette o) o I.residual (pathRatio U n) ν (raw i) (rate i) := by
    intro i
    have p := M.column i o
    exact ⟨p.unit,fun Y nd len away=>(p.count Y nd len away).grow marg⟩
  refine ⟨⟨(M.bare o).unit,fun X nd len away=>((M.bare o).count X nd len away).grow marg⟩,
    ?_,?_,?_,?_,?_,fun x _=>(E.j2Anchor x).grow endp,scatter,?_⟩
  · intro i hr
    rw [←rates.2.2 i (of_decide_eq_true hr)]
    exact mrows i
  · intro i
    have h := E.j2Size i
    unfold endpointJ2
    by_cases hi : i∈A.rows.third <;> simpa only [hi,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] using h
  · intro x y diff _ _
    rw [A.j2_roster_count raw x y]
    have q := M.roster A.rows.third (.inr (.inr rfl)) A.launch_group_sizes.2.2 (j2Seat U n)
      rates.2.2 [x,y] (by simp [diff]) (by simp)
    simpa only [List.length_cons,List.length_nil,A.third] using q.grow stat
  · intro x y diff _ _
    exact (E.j2Mix x y diff).grow endp
  · intro i x hi _ hr
    have m := (E.j2Adj i x (of_decide_eq_true hi) hr).grow endp
    have q := E.j2Size i
    rw [ite_eq_left (of_decide_eq_true hi)] at q
    rw [q,Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_comm (pathRatio U n)]
    exact m
  · constructor
    · intro i
      rw [←rates.2.1 _ (A.fOwner_mem i)]
      exact mrows _
    · intro x y diff _ _
      have q := M.roster A.rows.second (.inr (.inl rfl)) A.launch_group_sizes.2.1 (j1Seat U n)
        rates.2.1 [x,y] (by simp [diff]) (by simp)
      rw [←A.fOwner_list,List.countP_map] at q
      simpa only [Function.comp_def,List.all_cons,List.all_nil,Bool.and_true,List.length_cons,
        List.length_nil,List.length_map,List.length_finRange,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using q.grow stat

include M E rate_eq in
theorem true_raw_d_tests (o : Fin N) {ν : Rat} (marg : ξ+1≤ν) (stat : ξ≤ν) (endp : e≤ν) :
    RawDTests (oddPalette o) o I.residual (fun i=>raw (A.dOwner i)) (fun i=>allRowEnds I (A.dOwner i))
      (U.rows n) (j0Seat U n) (pathRatio U n) ν G0 := by
  have rates := (A.canonical_rate_modes rate_eq).1
  refine ⟨⟨(M.bare o).unit,fun X nd len away=>((M.bare o).count X nd len away).grow marg⟩,?_,?_,?_,?_⟩
  · intro i
    have h := M.column (A.dOwner i) o
    rw [rates _ (A.dOwner_mem i)] at h
    exact ⟨h.unit,fun X nd len away=>(h.count X nd len away).grow marg⟩
  · intro X nd len _
    have p := M.roster A.rows.first (.inl rfl) A.launch_group_sizes.1 (j0Seat U n) rates X nd len
    rw [←A.dOwner_list,List.countP_map] at p
    simpa only [FStock.guestCount,Function.comp_def,List.length_map,List.length_finRange] using p.grow stat
  · intro i x _ hx
    exact (E.j0Row _ x (A.dOwner_mem i) hx).grow endp
  · intro x _ X nd rank _ xn
    have p := E.j0Mix x X nd rank xn
    rw [←A.dOwner_list,List.countP_map] at p
    simpa only [FStock.guestCount,Function.comp_def,in_all_row_ends] using p.grow endp

end BHPT.AtomPrep.Parity.PathOpening
