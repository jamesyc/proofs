module
public import BHPT.SmallCoreNamedSlots
public import BHPT.SmallCoreTerminalPriorInvoice

@[expose] public section

/-! Pass from per-block original occurrences and a fringe receipt to a
packing of the *given* input.  No identification by cardinals, and in
particular no blank family of the same length, is used. -/
namespace BHPT.SmallCore.Regular
open Assisted

theorem RosterSource.mass_eq {F : Family g} {G : Family b} (r : RosterSource F G)
    (L : List (Fin b)) : mass (L.flatMap r.bin) (sizes F)=mass L (sizes G) := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,mass_append_exact,r.count,ih]
    rfl

theorem NamedRoster.whole_length {F : Family g} {A : List (Orientation.Arc w)}
    (h : NamedRoster F (List.finRange g) A) : A.length=totalEdges F := by
  rw [h.pay_length]
  simp only [mass,totalEdges,Regular.sizes,Series,List.finRange,List.map_ofFn,Function.comp_def]

namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (r : RosterSource F G)

def remaining : List (Fin g) := Z.activeFringe.flatMap r.bin++r.extras

theorem remaining_split :
    (Z.remaining r++Z.chosen.regular.flatten.flatMap r.bin).Perm (List.finRange g) := by
  have e := (Z.regular_split.flatMap_right r.bin).append_right r.extras
  rw [List.flatMap_append] at e
  have s := (List.perm_append_comm (l₁:=r.extras) (l₂:=Z.chosen.regular.flatten.flatMap r.bin)).append_left
    (Z.activeFringe.flatMap r.bin)
  rw [←List.append_assoc,←List.append_assoc] at s
  exact s.trans (e.trans r.all)

theorem remaining_mass :
    mass (Z.remaining r) (Regular.sizes F)+
      Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
      totalEdges F := by
  rw [Z.regular_exact_mass,←r.mass_eq,←mass_append_exact]
  have h := ((Z.remaining_split r).map (Regular.sizes F)).sum_nat
  exact h.trans (by simp only [totalEdges,Regular.sizes,Series,List.finRange,List.map_ofFn,Function.comp_def])

theorem regular_bill {w : Nat}
    (E : (i : Fin Z.l)→(j : Fin (width n R))→Edge.Embedding
      (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len j).order w) :
    NamedRoster F (Z.chosen.regular.flatten.flatMap r.bin) ((List.finRange Z.l).flatMap (fun i =>
      (Leaf.occurrences (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)).map
        (fun a => (Edge.map (E i a.1) a.2).val))) := by
  apply r.apply (List.nodup_append.mp ((Z.remaining_split r).nodup_iff.mpr (List.nodup_finRange _))).2.1
  have eq : (List.finRange Z.l).flatMap Z.regBlock=Z.chosen.regular.flatten := by
    rw [List.flatMap_def]
    have gen (X : List (List (Fin (m+1)))) : (List.finRange X.length).map X.get=X := by
      simpa only [List.finRange,List.map_ofFn,Function.comp_def] using
        (show List.ofFn X.get=X from List.ofFn_getElem)
    rw [gen Z.chosen.regular]
  rw [←eq]
  exact NamedRoster.of_blocks Z.regBlock _
    (eq.symm ▸ Z.regular_nodup)
    (fun i _ => NamedRoster.of_block (Z.regRow i).len (Z.local_nodup (Z.reg_mem i)) (E i))

theorem regular_join {w : Nat} {old : List (Orientation.Arc w)}
    (paid : NamedRoster F (Z.remaining r) old)
    (E : (i : Fin Z.l)→(j : Fin (width n R))→Edge.Embedding
      (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len j).order w) :
    NamedRoster F (List.finRange g) (old++(List.finRange Z.l).flatMap (fun i =>
      (Leaf.occurrences (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)).map
        (fun a => (Edge.map (E i a.1) a.2).val))) :=
  (paid.append (Z.regular_bill r E)
    ((Z.remaining_split r).nodup_iff.mpr (List.nodup_finRange _))).permute (Z.remaining_split r) .rfl

end Layout
end BHPT.SmallCore.Regular
