module
public import BHPT.SmallCorePhysicalRoleRows

@[expose] public section

/-! Row sums and finite grouping are computed on the actual
incidence list. These lemmas preserve all individual copy IDs. -/
namespace BHPT.SmallCore.SafePairs
variable {α β : Type}

theorem rowMass_congr (L : List α) (u w : α→Rat) (eq : ∀ e∈L,u e=w e) :
    rowMass L u=rowMass L w :=
  congrArg List.sum (List.map_congr_left eq)

theorem rowMass_perm {L R : List α} (h : L.Perm R) (w : α→Rat) :
    rowMass L w=rowMass R w := by
  induction h with
  | nil => rfl
  | cons e _ ih => exact congrArg (fun t => w e+t) ih
  | swap e f L =>
    change w _+(w _+rowMass L w)=w _+(w _+rowMass L w)
    simp [rowMass,Rat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem rowMass_map (L : List α) (f : α→β) (w : β→Rat) :
    rowMass (L.map f) w=rowMass L (fun e => w (f e)) := by
  simp only [rowMass,List.map_map,Function.comp_def]

theorem rowMass_filter (L : List α) (q : α→Bool) (w : α→Rat) :
    rowMass (L.filter q) w=rowMass L (fun e => if q e then w e else 0) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    cases h : q e <;> simp [rowMass] at ih <;>
      simp [rowMass,h,ih,Rat.zero_add]

theorem rowMass_point [DecidableEq β] (L : List β) (nd : L.Nodup) (k : β) (w : Rat) :
    rowMass L (fun e => if k=e then w else 0) = (if k∈L then w else 0) := by
  induction L with
  | nil => simp [rowMass]
  | cons e L ih =>
    have a := List.nodup_cons.mp nd
    have fresh := a.1
    have b := ih a.2
    change (if k=e then w else 0)+rowMass L _=_
    rw [b]
    by_cases h : k=e
    · subst e; simp [fresh,Rat.add_zero]
    · simp [h,Rat.zero_add]

theorem rowMass_groups [DecidableEq β] (all : List β) (nd : all.Nodup)
    (L : List α) (key : α→β) (w : α→Rat) (covered : ∀ e∈L,key e∈all) :
    rowMass all (fun j => rowMass (bucket L key j) w)=rowMass L w := by
  induction L with
  | nil =>
    change rowMass all (fun _ => 0)=0
    rw [rowMass_const,Rat.zero_mul]
  | cons e L ih =>
    have row (j : β) :
        rowMass (bucket (e::L) key j) w=(if key e=j then w e else 0)+rowMass (bucket L key j) w := by
      by_cases h : key e=j
      · simp [bucket,h,rowMass]
      · simp [bucket,h,Rat.zero_add]
    have tr := rowMass_congr all _ _ (fun j _ => row j)
    rw [tr,rowMass_add,rowMass_point all nd (key e) (w e)]
    rw [ite_eq_left (covered e List.mem_cons_self),ih (fun x h => covered x (List.mem_cons_of_mem e h))]
    rfl

namespace Shares.Choice
variable {l p : Nat} {S : Shares l p} (C : S.Choice)

theorem unchanged_large (a : Fin (p+p)) (off : S.isSmall a=false) :
    C.incFinal a=S.incBase a := by
  revert off
  refine Fin.addCases ?_ ?_ a
  · intro e h
    simp only [Shares.isSmall,Pairs.incidence,Fin.addCases_left,id_eq] at h
    simp only [incFinal,Shares.incBase,Fin.addCases_left,lowFinal,h,Bool.false_eq_true,ite_false]
  · intro e h
    simp only [Shares.isSmall,Pairs.incidence,Fin.addCases_right,id_eq] at h
    simp only [incFinal,Shares.incBase,Fin.addCases_right,highFinal,lowFinal,h,
      Bool.false_eq_true,ite_false,Shares.high]

theorem smaller_first (e : Fin p) (off : S.small e=false) :
    C.incFirst (S.smallerInc e)=C.take e := by
  by_cases take : e∈C.roles.K <;> cases h : S.lowSmaller e <;>
    simp only [Shares.smallerInc,off,take,h,incFirst,firstLow,Choice.take,
      Shares.lowInc,Shares.highInc,Pairs.lowerInc,Pairs.upperInc,
      Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true,Bool.not_true,Bool.not_false,
      ite_true,ite_false,decide_true,decide_false]

theorem larger_first (e : Fin p) (off : S.small e=false) :
    C.incFirst (S.largerInc e)=!C.take e := by
  by_cases take : e∈C.roles.K <;> cases h : S.lowSmaller e <;>
    simp only [Shares.largerInc,off,take,h,incFirst,firstLow,Choice.take,
      Shares.lowInc,Shares.highInc,Pairs.lowerInc,Pairs.upperInc,
      Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true,Bool.not_true,Bool.not_false,
      ite_true,ite_false,decide_true,decide_false]

theorem row_drift (x : Fin l) :
    rowMass (S.row x) S.incBase-(1:Rat)/25≤rowMass (S.row x) C.incFinal ∧
    rowMass (S.row x) C.incFinal≤rowMass (S.row x) S.incBase+(1:Rat)/25 := by
  let F := (S.smallRow x).filter C.incFirst
  let R := (S.smallRow x).filter (fun a => !C.incFirst a)
  have first : rowMass F C.incFinal = rowMass F S.incBase + (-(1:Rat)/25)*(F.length:Rat) := by
    rw [←rowMass_const F (-(1:Rat)/25),←rowMass_add]
    apply rowMass_congr
    intro a mem
    obtain ⟨u,v⟩ := List.mem_filter.mp mem
    have sm := (List.mem_filter.mp u).2
    rw [C.small_final a sm,v]
    grind
  have second : rowMass R C.incFinal = rowMass R S.incBase + ((1:Rat)/25)*(R.length:Rat) := by
    rw [←rowMass_const R ((1:Rat)/25),←rowMass_add]
    apply rowMass_congr
    intro a mem
    obtain ⟨u,v⟩ := List.mem_filter.mp mem
    have sm := (List.mem_filter.mp u).2
    have no : C.incFirst a=false := by cases h : C.incFirst a <;> simp [h] at v ⊢
    rw [C.small_final a sm,no]
    grind
  have a := rowMass_partition (S.row x) S.isSmall S.incBase
  have b := rowMass_partition (S.row x) S.isSmall C.incFinal
  change rowMass (S.row x) S.incBase =
    rowMass (S.smallRow x) S.incBase+rowMass (S.largeRow x) S.incBase at a
  change rowMass (S.row x) C.incFinal =
    rowMass (S.smallRow x) C.incFinal+rowMass (S.largeRow x) C.incFinal at b
  have same : rowMass (S.largeRow x) C.incFinal=rowMass (S.largeRow x) S.incBase := by
    apply rowMass_congr
    intro e em
    have h := (List.mem_filter.mp em).2
    exact C.unchanged_large e (by cases d : S.isSmall e <;> simp [d] at h ⊢)
  have c := rowMass_partition (S.smallRow x) C.incFirst S.incBase
  have d := rowMass_partition (S.smallRow x) C.incFirst C.incFinal
  change rowMass (S.smallRow x) S.incBase=rowMass F S.incBase+rowMass R S.incBase at c
  change rowMass (S.smallRow x) C.incFinal=rowMass F C.incFinal+rowMass R C.incFinal at d
  have counts := C.small_counts_balance x
  change F.length≤R.length+1 ∧ R.length≤F.length+1 at counts
  have f := Rat.natCast_le_natCast.mpr counts.1
  have r := Rat.natCast_le_natCast.mpr counts.2
  push_cast at f r
  rw [a,b,c,d,same,first,second]
  grind

end Shares.Choice
end BHPT.SmallCore.SafePairs
