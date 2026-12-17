module
public import BHPT.SmallCoreTinyNativeJoin

@[expose] public section

/-! Exact finite selection for internal diffuse-block payments.
An ordinary tail pays from the remaining native leaf-copy stock;
an exceptional tail pays from its physical owner roster. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs
variable {α β : Type}

theorem weighted_cut (tails : List α) (guests : List β)
    (rel : α→β→Prop) [DecidableRel rel] (weight : α→β→Rat) (κ ν : Rat) (κ0 : 0<κ) (ratio : ν≤κ)
    (an : tails.Nodup) (bn : guests.Nodup)
    (nonneg : ∀ a∈tails,∀ i∈guests,0≤weight a i)
    (zero : ∀ a∈tails,∀ i∈guests,¬rel a i→weight a i=0)
    (row : ∀ a∈tails,κ≤rowMass guests (weight a))
    (col : ∀ i∈guests,rowMass tails (fun a => weight a i)≤ν) :
    Hall.CutCondition rel tails guests := by
  classical
  intro X xn sub
  let Y := Hall.neighbors rel X guests
  have ys : Y⊆guests := fun y hy => ((Hall.mem_neighbors rel).mp hy).1
  have yn : Y.Nodup := bn.filter _
  have c (a : α) (ax : a∈X) : rowMass guests (weight a)=rowMass Y (weight a) := by
    let L := guests.filter (fun i => decide (i∈Y))
    have e : L.Perm Y := (List.perm_ext_iff_of_nodup (bn.filter _) yn).mpr
      (by intro i; simp; exact fun h => ys h)
    rw [←rowMass_perm e,rowMass_filter]
    apply rowMass_congr
    intro i im
    by_cases iy : i∈Y
    · simp [iy]
    · have n : ¬rel a i := fun r => iy ((Hall.mem_neighbors rel).mpr ⟨im,a,ax,r⟩)
      simp [iy,zero a (sub ax) i im n]
  have smallCol (i : β) (iy : i∈Y) : rowMass X (fun a => weight a i)≤ν := by
    let L := tails.filter (fun a => decide (a∈X))
    have e : L.Perm X := (List.perm_ext_iff_of_nodup (an.filter _) xn).mpr
      (by intro a; simp; exact fun h => sub h)
    rw [←rowMass_perm e,rowMass_filter]
    apply Rat.le_trans _ (col i (ys iy))
    apply rowMass_le
    intro a ha
    by_cases hx : a∈X
    · simp [hx]
    · simp [hx,nonneg a ha i (ys iy)]
  have lower := rowMass_le X (fun _ => κ) (fun a => rowMass Y (weight a)) (fun a ax =>
    (c a ax) ▸ row a (sub ax))
  rw [rowMass_const,MaskGram.rowMass_swap] at lower
  have upper := rowMass_le Y _ (fun _ => ν) smallCol
  rw [rowMass_const] at upper
  have fine := Rat.mul_le_mul_of_nonneg_right ratio (Rat.natCast_nonneg (a:=Y.length))
  apply Rat.natCast_le_natCast.mp
  apply Rat.le_of_mul_le_mul_left _ κ0
  exact Rat.le_trans lower (Rat.le_trans upper fine)

theorem ordinary_matching [DecidableEq α] [DecidableEq β] (tails : List α) (guests : List β)
    (rel : α→β→Prop) [DecidableRel rel] (weight : α→β→Rat) (t : Rat) (t0 : 0<t)
    (an : tails.Nodup) (bn : guests.Nodup)
    (nonneg : ∀ a∈tails,∀ i∈guests,0≤weight a i)
    (zero : ∀ a∈tails,∀ i∈guests,¬rel a i→weight a i=0)
    (row : ∀ a∈tails,(75:Rat)/100*t≤rowMass guests (weight a))
    (col : ∀ i∈guests,rowMass tails (fun a => weight a i)≤(59:Rat)/100*t) :
    Nonempty (Hall.Selection rel tails guests) := by
  have price : (0:Rat)<(75:Rat)/100*t := Rat.mul_pos (by decide +kernel) t0
  have cut : (59:Rat)/100*t≤(75:Rat)/100*t :=
    Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (Rat.le_of_lt t0)
  exact Hall.solve rel an bn
    (weighted_cut tails guests rel weight _ _ price cut an bn nonneg zero row col)

theorem owner_cut (tails : List α) (owners : List β)
    (owns allowed : α→β→Prop) [DecidableRel owns] [DecidableRel allowed]
    (on : owners.Nodup)
    (expands : ∀ X : List α,X.Nodup→X⊆tails→3*X.length≤(Hall.neighbors owns X owners).length)
    (two : ∀ a∈tails,(owners.filter (fun i => decide (owns a i ∧ ¬allowed a i))).length≤2) :
    Hall.CutCondition allowed tails owners := by
  classical
  intro X xn sub
  let O := Hall.neighbors owns X owners
  let Y := Hall.neighbors allowed X owners
  let Bad := X.flatMap (fun a => owners.filter (fun i => decide (owns a i ∧ ¬allowed a i)))
  have obs : ∀ i∈O,i∈Y++Bad := by
    intro i hm
    by_cases h : i∈Y
    · exact List.mem_append_left _ h
    · obtain ⟨avail,a,ha,own⟩ := (Hall.mem_neighbors owns).mp hm
      have bad : ¬allowed a i := fun e => h ((Hall.mem_neighbors allowed).mpr ⟨avail,a,ha,e⟩)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_filter.mpr
        ⟨avail,decide_eq_true ⟨own,bad⟩⟩⟩)
  have p : O.Nodup := on.filter _
  have n := p.length_le_of_subset obs
  rw [List.length_append] at n
  have bs : Bad.length≤2*X.length :=
    BlockEligibility.flatMap_cap _ _ 2 (fun a ax => two a (sub ax))
  have cut := expands X xn sub
  change 3*X.length≤O.length at cut
  change X.length≤Y.length
  omega

theorem exceptional_matching [DecidableEq α] [DecidableEq β] (tails : List α) (owners : List β)
    (owns allowed : α→β→Prop) [DecidableRel owns] [DecidableRel allowed]
    (tn : tails.Nodup) (on : owners.Nodup)
    (expands : ∀ X : List α,X.Nodup→X⊆tails→3*X.length≤(Hall.neighbors owns X owners).length)
    (two : ∀ a∈tails,(owners.filter (fun i => decide (owns a i ∧ ¬allowed a i))).length≤2) :
    Nonempty (Hall.Selection allowed tails owners) :=
  Hall.solve allowed tn on (owner_cut tails owners owns allowed on expands two)

end BHPT.SmallCore.BlockEligibility.Internal
