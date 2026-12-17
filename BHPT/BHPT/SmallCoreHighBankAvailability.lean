module
public import BHPT.SmallCoreNativePrimaryAvailability

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs BlockEligibility SampleFactorial.Tickets
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def highDonor₀ : List (Fin (m+1+p)) := Z.bank.first.flatten.map (activeHost p)
def highDonor₁ : List (Fin (m+1+p)) := Z.bank.second.flatten.map (activeHost p)

private theorem split_nd :
    (Z.bank.first.flatten++(Z.bank.second.flatten++
      (Z.bank.dedicated.flatten++Z.bank.rest.flatten))).Nodup := by
  have p := Z.bank.split.flatten
  simp only [List.flatten_append] at p
  have nd := (List.nodup_append.mp
    (Z.original_labels.nodup_iff.mpr (List.nodup_finRange _))).2.1
  exact p.nodup_iff.mpr (List.nodup_append.mp (List.nodup_append.mp nd).1).1

theorem high_donors_nodup : Z.highDonor₀.Nodup ∧ Z.highDonor₁.Nodup := by
  have nd := List.nodup_append.mp Z.split_nd
  have inject (u v : Fin (m+1)) (ne : u≠v) (eq : activeHost p u=activeHost p v) : False :=
    ne (Fin.ext (congrArg (fun a : Fin (m+1+p) => a.val) eq))
  exact ⟨List.Pairwise.map _ inject nd.1,
    List.Pairwise.map _ inject (List.nodup_append.mp nd.2.1).1⟩

private theorem high_donor_distinct {a b : Fin (m+1)}
    (am : a∈Z.bank.first.flatten) (bm : b∈Z.bank.second.flatten) : a≠b :=
  (List.nodup_append.mp Z.split_nd).2.2 a am b (List.mem_append_left _ bm)

theorem high_donors_apart : ∀ y∈Z.highDonor₀,y∉Z.highDonor₁ := by
  intro y y0 y1
  obtain ⟨u,u0,rfl⟩ := List.mem_map.mp y0
  obtain ⟨v,v1,eq⟩ := List.mem_map.mp y1
  exact Z.high_donor_distinct u0 v1 (Fin.ext (congrArg (fun a : Fin (m+1+p) => a.val) eq.symm))

theorem donor0_sub : Z.highDonor₀⊆Z.donorLabels := by
  intro a am
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp am
  have p := Z.bank.split.flatten
  simp only [List.flatten_append] at p
  exact List.mem_map.mpr ⟨u,p.mem_iff.mp (List.mem_append_left _ um),rfl⟩

theorem donor1_sub : Z.highDonor₁⊆Z.donorLabels := by
  intro a am
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp am
  have p := Z.bank.split.flatten
  simp only [List.flatten_append] at p
  exact List.mem_map.mpr ⟨u,p.mem_iff.mp (List.mem_append_right _ (List.mem_append_left _ um)),rfl⟩

theorem excluded_outside_high_donors {x : Fin (m+1)} (h : x∈excluded F m D) :
    activeHost p x∉Z.highDonor₀++Z.highDonor₁ := by
  intro q
  have hm := (List.mem_append.mp q).elim (fun h => Z.donor0_sub h) (fun h => Z.donor1_sub h)
  exact (Hall.mem_without.mp (Z.donor_sub_outer hm)).2
    (List.mem_map.mpr ⟨x,h,rfl⟩)

abbrev selected := Z.chosen.donors++Z.chosen.regular

theorem selected_flat_nd : Z.selected.flatten.Nodup := by
  have u := (List.nodup_append.mp Z.roster.distinct).1
  exact Z.chosen.split.flatten.nodup_iff.mpr u

/-- Names paid by the actual original core/internal-leaf embeddings,
not by an independently chosen complete-clique certificate. -/
noncomputable def internalNames : List (Orientation.Arc (m+1+p)) :=
  Z.selected.attach.flatMap fun row =>
    let B := (Z.row row.val row.property).paid
    let f := Z.rowLoc row.val row.property
    (MultiLeaf.oldNames B.core.frames++B.paid.map Heavy.NativePrimary.paidName).map
      (fun a => Orientation.name (f.toFun a.1,f.toFun a.2))

theorem internal_support {x y : Fin (m+1+p)}
    (h : Orientation.name (x,y)∈Z.internalNames) :
    ∃ B∈Z.selected,∃ u∈B,∃ v∈B,activeHost p u=x ∧ activeHost p v=y := by
  obtain ⟨row,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,eq⟩ := List.mem_map.mp hm
  let f := Z.rowLoc row.val row.property
  change Orientation.name (f.toFun a.1,f.toFun a.2)=Orientation.name (x,y) at eq
  have member (i : Fin (width n R)) :
      ∃ z∈row.val,activeHost p z=f.toFun i :=
    ⟨_,List.get_mem _ _,rfl⟩
  obtain ⟨u,um,hu⟩ := member a.1
  obtain ⟨v,vm,hv⟩ := member a.2
  rcases Leaf.sorted_name_inj eq with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨row.val,row.property,u,um,v,vm,hu.trans l,hv.trans r⟩
  · exact ⟨row.val,row.property,v,vm,u,um,hv.trans r,hu.trans l⟩

theorem pivot_contact_fresh {x : Fin (m+1)} (xU : x∈excluded F m D) (y : Fin (m+1+p)) :
    Orientation.name (activeHost p x,y)∉Z.internalNames := by
  intro bad
  obtain ⟨B,bm,u,um,_,_,he,_⟩ := Z.internal_support bad
  have eq : u=x := Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) he)
  have keep := eq ▸ Z.row_member bm um
  obtain ⟨i,im,ix⟩ := (excluded_iff F m D x).mp xU
  exact (kept_iff F m D x).mp keep i ix im

theorem high_cross_fresh {x y : Fin (m+1+p)}
    (xY : x∈Z.highDonor₀) (yY : y∈Z.highDonor₁) :
    Orientation.name (x,y)∉Z.internalNames := by
  intro bad
  obtain ⟨B,bm,u,um,v,vm,ux,vy⟩ := Z.internal_support bad
  obtain ⟨a,am,ax⟩ := List.mem_map.mp xY
  obtain ⟨b,bm',by'⟩ := List.mem_map.mp yY
  have eu : u=a := Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) (ux.trans ax.symm))
  have ev : v=b := Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) (vy.trans by'.symm))
  subst a
  subst b
  obtain ⟨C,cm,uc⟩ := List.mem_flatten.mp am
  obtain ⟨E,em,ve⟩ := List.mem_flatten.mp bm'
  have cSel : C∈Z.selected :=
    List.mem_append_left _ (Z.bank.split.mem_iff.mp (List.mem_append_left _ cm))
  have eSel : E∈Z.selected :=
    List.mem_append_left _ (Z.bank.split.mem_iff.mp (List.mem_append_right _
      (List.mem_append_left _ em)))
  have cb := row_unique Z.selected_flat_nd cSel bm uc um
  have eb := row_unique Z.selected_flat_nd eSel bm ve vm
  have newU : u∈Z.bank.second.flatten := List.mem_flatten_of_mem em (eb.symm ▸ um)
  exact Z.high_donor_distinct am newU rfl

end BHPT.SmallCore.Regular.Layout
