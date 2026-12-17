module
public import BHPT.SmallCoreHybridEntered

@[expose] public section

/-! Simultaneously take all weighted concentration tests on one
hybrid physical walk; neither frozen dummy labels nor deterministic
singleton draws are replaced by extra randomized room. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.Walk
open SafePairs Coins Nibble
open Chronology (Ledger Task)
variable {F : Family b} {r p : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b} {stop : Ledger F r→Bool}
  {policy : Policy P mode F r} {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length}
  {B : Rat}

theorem tiny_paid_selection (D : Walk P mode a stop policy S T R)
    (B0 : 0≤B) (W : List (Test F p r B)) (N K : Nat) (z : Rat) (z0 : 0<z)
    (large : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (means : ∀ e∈W,∀ tr,R.Reached tr→((D.score B0 e.read e.bounded).observed tr).2≤2)
    (many : (4:Rat)*(W.length:Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ tr,R.Reached tr ∧
      (∀ e∈W, ∃ u, Program.Paid (P:=P) (mode:=mode) (stop:=stop) e.read S T tr (D.realized tr) u ∧
        (if e.negative then ((D.score B0 e.read e.bounded).observed tr).2-u
          else u-((D.score B0 e.read e.bounded).observed tr).2)<z) := by
  let f (e : Test F p r B) := (D.score B0 e.read e.bounded,e.negative)
  let V := W.map f
  have h (e : Score B R × Bool) (he : e∈V) (tr : List (Fin b)) (live : R.Reached tr) :
      (e.1.observed tr).2≤2 := by
    obtain ⟨d,dm,de⟩ := List.mem_map.mp he
    subst e
    exact means d dm tr live
  have m : (4:Rat)*(V.length:Rat)+1≤(2:Rat)^dyadicOrder N K := by
    simpa only [V,List.length_map] using many
  obtain ⟨tr,live,g⟩ := tiny_select_trace B0 V N K z z0 large tiny h m
  refine ⟨tr,live,?_⟩
  intro e he
  let O := (D.score B0 e.read e.bounded).observed tr
  let u := (D.score B0 e.read e.bounded).rawTotal tr
  refine ⟨u,D.reached_paid tr live B0 e.read e.bounded,?_⟩
  have e0 : O.1+O.2=u := (D.score B0 e.read e.bounded).observed_parts tr live
  have c := g (f e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  change (if e.negative then -O.1 else O.1)<z at c
  change (if e.negative then O.2-u else u-O.2)<z
  cases d : e.negative <;> simp [d] at c ⊢ <;> grind

theorem exact_no_stop (scale : Nat) (scale0 : 0<scale) (j : Fin r)
    (D : Walk P mode a (capStop scale j) policy S T R)
    (B0 : 0≤B) (extra : List (Test F p r B)) (N K : Nat) (z : Rat)
    (z0 : 0<z) (z1 : z≤1) (large : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (fit : ∀ t∈T,normalizedIncrement scale t j≤B)
    (start : ∀ x,S.usage j x=0)
    (hostMeans : ∀ x tr,R.Reached tr→
      ((D.score B0 (physicalRead scale B j x) (physical_read_bounds scale B B0 j x)).observed tr).2≤2)
    (extraMeans : ∀ e∈extra,∀ tr,R.Reached tr→((D.score B0 e.read e.bounded).observed tr).2≤2)
    (many : (4:Rat)*((b+extra.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ tr,R.Reached tr ∧ Chronology.Trace P mode S T tr (D.realized tr) ∧
      (∀ x,(D.realized tr).usage j x≤4*scale) ∧
      ∀ e∈extra, ∃ u,Program.Paid (P:=P) (mode:=mode) (stop:=capStop scale j) e.read S T tr (D.realized tr) u ∧
        (if e.negative then ((D.score B0 e.read e.bounded).observed tr).2-u
          else u-((D.score B0 e.read e.bounded).observed tr).2)<z := by
  let host := fun x : Fin b => namedTest (p:=p) (F:=F) scale B B0 j x false
  let L := (List.finRange b).map host++extra
  have every (e : Test F p r B) (yes : e∈L) (tr : List (Fin b)) (live : R.Reached tr) :
      ((D.score B0 e.read e.bounded).observed tr).2≤2 := by
    rcases List.mem_append.mp yes with old | more
    · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp old
      exact hostMeans x tr live
    · exact extraMeans e more tr live
  have amount : (4:Rat)*(L.length:Rat)+1≤(2:Rat)^dyadicOrder N K := by
    simpa only [L,List.length_append,List.length_map,List.length_finRange] using many
  obtain ⟨tr,live,placed⟩ := D.tiny_paid_selection B0 L N K z z0 large tiny every amount
  have load (x : Fin b) : (D.realized tr).usage j x≤4*scale := by
    obtain ⟨u,paid,err⟩ := placed (host x) (List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
    have edge := paid.materializes_load scale scale0 B j x fit
    have mean := hostMeans x tr live
    change u-((D.score B0 (physicalRead scale B j x) (physical_read_bounds scale B B0 j x)).observed tr).2<z at err
    have ub : u≤4 := by grind
    have fee := Rat.mul_le_mul_of_nonneg_right ub (Rat.natCast_nonneg (a:=scale))
    simp only [start x,Rat.natCast_ofNat,Rat.zero_add] at edge
    rw [edge,show (4:Rat)*(scale:Rat)=((4*scale:Nat):Rat) by push_cast; rfl] at fee
    exact Rat.natCast_le_natCast.mp fee
  have safe := (capStop_iff scale j (D.realized tr)).mpr load
  have use := (D.reached_paid tr live B0 (physicalRead scale B j a) (physical_read_bounds scale B B0 j a)).forget
  refine ⟨tr,live,Program.used_if_not_stopped use safe,load,?_⟩
  exact fun e yes => placed e (List.mem_append_right _ yes)

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.Walk
