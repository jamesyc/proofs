module
public import BHPT.SmallCoreHighBankAvailability

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev Host := Fin (m+1+p)

def dedicatedLabels : List (Host (m:=m) (p:=p)) :=
  Z.bank.dedicated.flatten.map (activeHost p)
def restLabels : List (Host (m:=m) (p:=p)) :=
  Z.bank.rest.flatten.map (activeHost p)
def exceptionalLabels : List (Host (m:=m) (p:=p)) :=
  Z.roster.debris.map (activeHost p)++(List.finRange p).map (fun x => x.natAdd (m+1))

abbrev highLabels := Z.highDonor₀++Z.highDonor₁
abbrev outerLabels := Z.exceptionalLabels++Z.restLabels

private theorem bank_flat :
    (Z.bank.first.flatten++(Z.bank.second.flatten++
      (Z.bank.dedicated.flatten++Z.bank.rest.flatten))).Perm Z.chosen.donors.flatten := by
  simpa only [List.flatten_append] using Z.bank.split.flatten

theorem donor_palette_partition :
    (Z.highLabels++(Z.dedicatedLabels++Z.restLabels)).Perm Z.donorLabels := by
  simpa [highDonor₀,highDonor₁,dedicatedLabels,restLabels,donorLabels,List.map_append,
    List.append_assoc] using Z.bank_flat.map (activeHost p)

theorem exceptional_palette_partition :
    (primaryLabels F m p D++(Z.donorLabels++Z.exceptionalLabels)).Perm Z.fringeLabels := by
  simp [primaryLabels,donorLabels,exceptionalLabels,fringeLabels,activeFringe,List.append_assoc]

theorem special_palettes :
    (primaryLabels F m p D++(Z.highLabels++(Z.dedicatedLabels++Z.outerLabels))).Perm
      Z.fringeLabels := by
  have eq := (Z.donor_palette_partition.append_right Z.exceptionalLabels).append_left
    (primaryLabels F m p D)
  have swap := ((List.perm_append_comm (l₁:=Z.exceptionalLabels)
      (l₂:=Z.restLabels)).append_left Z.dedicatedLabels).append_left Z.highLabels
  have pre := swap.append_left (primaryLabels F m p D)
  have join := (by
    simpa only [List.append_assoc] using eq :
    (primaryLabels F m p D++(Z.highLabels++(Z.dedicatedLabels++
      (Z.restLabels++Z.exceptionalLabels)))).Perm
      (primaryLabels F m p D++(Z.donorLabels++Z.exceptionalLabels)))
  exact pre.trans (join.trans Z.exceptional_palette_partition)

theorem special_palettes_nodup :
    (primaryLabels F m p D++(Z.highLabels++(Z.dedicatedLabels++Z.outerLabels))).Nodup :=
  Z.special_palettes.nodup_iff.mpr Z.fringe_nodup

theorem primary_outside_outer {x : Host (m:=m) (p:=p)}
    (h : x∈primaryLabels F m p D) : x∉Z.outerLabels := by
  intro t
  exact (List.nodup_append.mp Z.special_palettes_nodup).2.2 x h x
    (List.mem_append_right _ (List.mem_append_right _ t)) rfl

theorem high_outside_outer {x : Host (m:=m) (p:=p)} (h : x∈Z.highLabels) :
    x∉Z.outerLabels := by
  intro t
  have nd := (List.nodup_append.mp Z.special_palettes_nodup).2.1
  exact (List.nodup_append.mp nd).2.2 x h x (List.mem_append_right _ t) rfl

theorem high_outside_dedicated {x : Host (m:=m) (p:=p)} (h : x∈Z.highLabels) :
    x∉Z.dedicatedLabels := by
  intro t
  have nd := (List.nodup_append.mp Z.special_palettes_nodup).2.1
  exact (List.nodup_append.mp nd).2.2 x h x (List.mem_append_left _ t) rfl

theorem dedicated_outside_primary {x : Host (m:=m) (p:=p)}
    (h : x∈Z.dedicatedLabels) : x∉primaryLabels F m p D := by
  intro t
  exact (List.nodup_append.mp Z.special_palettes_nodup).2.2 x t x
    (List.mem_append_right _ (List.mem_append_left _ h)) rfl

theorem rest_sub_donors : Z.restLabels⊆Z.donorLabels := by
  intro x hx
  exact Z.donor_palette_partition.mem_iff.mp
    (List.mem_append_right _ (List.mem_append_right _ hx))

theorem dedicated_sub_donors : Z.dedicatedLabels⊆Z.donorLabels := by
  intro x hx
  exact Z.donor_palette_partition.mem_iff.mp
    (List.mem_append_right _ (List.mem_append_left _ hx))

theorem dedicated_nodup : Z.dedicatedLabels.Nodup :=
  (List.nodup_append.mp ((List.nodup_append.mp
    (List.nodup_append.mp Z.special_palettes_nodup).2.1).2.1)).1

end BHPT.SmallCore.Regular.Layout
