module
public import BHPT.SmallCoreAssistedPanelOwnership
public import BHPT.SmallCoreSpecialPalettes

@[expose] public section

namespace BHPT.SmallCore.Assisted

def homeDebits (B : List (List (Fin w))) : List (Edge w) :=
  B.flatMap (fun row => (cliqueZone row).edges)

theorem home_debit_support (B : List (List (Fin w))) :
    ∀ e∈homeDebits B,onPanel B.flatten e := by
  intro e h
  obtain ⟨row,rm,hm⟩ := List.mem_flatMap.mp h
  have zone := clique_iff_onPanel.mp hm
  exact ⟨List.mem_flatten.mpr ⟨row,rm,zone.1⟩,List.mem_flatten.mpr ⟨row,rm,zone.2⟩⟩

theorem home_debit_distinct {B : List (List (Fin w))} (nd : B.flatten.Nodup) :
    (homeDebits B).Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons a B ih =>
    rw [List.flatten_cons] at nd
    have t := List.nodup_append.mp nd
    change ((cliqueZone a).edges++homeDebits B).Nodup
    refine List.nodup_append.mpr ⟨(cliqueZone a).nodup,ih t.2.1,?_⟩
    intro e h f k same
    subst f
    exact t.2.2 e.low (clique_iff_onPanel.mp h).1 e.low (home_debit_support B e k).1 rfl

theorem home_debit_size {B : List (List (Fin w))} (nd : B.flatten.Nodup) (b : Nat)
    (sizes : ∀ row∈B,row.length≤b) :
    (homeDebits B).length≤B.flatten.length*b := by
  induction B with
  | nil => simp [homeDebits]
  | cons a B ih =>
    rw [List.flatten_cons] at nd ⊢
    have x := List.nodup_append.mp nd
    have prev := ih x.2.1 (fun r h => sizes r (List.mem_cons_of_mem _ h))
    have eq := cliqueZone_twice a x.1
    have hu := sizes a List.mem_cons_self
    have k := Nat.mul_le_mul_left a.length (show a.length-1≤b by omega)
    have atMost : (cliqueZone a).edges.length≤a.length*b := by omega
    change ((cliqueZone a).edges++homeDebits B).length≤_
    rw [List.length_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add atMost prev

theorem home_debit_degree {B : List (List (Fin w))} (nd : B.flatten.Nodup)
    (D : List (Fin w)) (b : Nat) (sizes : ∀ row∈B,row.length≤b) (x : Fin w) :
    (targetsInto (homeDebits B) D x).length≤b := by
  have off (B : List (List (Fin w))) (notIn : x∉B.flatten) :
      targetsInto (homeDebits B) D x=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨e,hm,eq⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    have h := List.mem_filter.mp hm
    have ht := home_debit_support B e h.1
    have ed : x=e.low ∨ x=e.high := of_decide_eq_true h.2
    exact notIn (ed.elim (fun t => t ▸ ht.1) (fun t => t ▸ ht.2))
  induction B with
  | nil => simp [homeDebits,targetsInto,debitTargets]
  | cons a B ih =>
    have k := List.nodup_append.mp nd
    change (targetsInto ((cliqueZone a).edges++homeDebits B) D x).length≤b
    rw [target_into_append,List.length_append]
    by_cases h : x∈a
    · have notB : x∉B.flatten := fun z => k.2.2 x h x z rfl
      have y := cliqueZone_degree a k.1 h
      have z := sizes a List.mem_cons_self
      have ht : (targetsInto (cliqueZone a).edges D x).length≤(cliqueZone a).degree x := by
        unfold targetsInto
        have a := List.length_filter_le (fun y => decide (y∈D)) (debitTargets (cliqueZone a).edges x)
        simpa only [debitTargets,List.length_map,Graph.degree,Graph.incident] using a
      rw [off B notB,List.length_nil]
      omega
    · have n : x∉([a] : List (List (Fin w))).flatten := by simpa using h
      have zero := off [a] n
      change targetsInto ((cliqueZone a).edges++[]) D x=[] at zero
      rw [List.append_nil] at zero
      rw [zero,List.length_nil,Nat.zero_add]
      exact ih k.2.1 (fun z h => sizes z (List.mem_cons_of_mem _ h))

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.Regular.Layout
open Assisted

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Y : Layout G F D n R δ β p qual)

def restBlocks : List (List (Fin (m+1+p))) :=
  Y.bank.rest.map (fun L => L.map (activeHost p))

def exceptionActive : List (Fin (m+1+p)) := Y.roster.debris.map (activeHost p)
def exceptionPassive (_Y : Layout G F D n R δ β p qual) : List (Fin (m+1+p)) := (List.finRange p).map (fun x => x.natAdd (m+1))

theorem rest_blk_exact : Y.restBlocks.flatten=Y.restLabels := by
  simp [restBlocks,restLabels]

theorem exception_separate : ((Y.exceptionActive++Y.exceptionPassive)++Y.restLabels).Nodup := by
  have h := Y.special_palettes_nodup
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.1).2.1

theorem rest_block_width (row : List (Fin (m+1+p))) (h : row∈Y.restBlocks) :
    row.length=width n R := by
  obtain ⟨B,bm,rfl⟩ := List.mem_map.mp h
  have dm : B∈Y.chosen.donors :=
    Y.bank.split.mem_iff.mp (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ bm)))
  have z := Y.chosen.paid_rows B (List.mem_append_left _ dm)
  obtain ⟨receipt⟩ := z
  simpa only [List.length_map] using receipt.len

/-- The actual reserved donor-block palette, and the complete
forbidden stock on its real original home labels. No possible edge
inside any of these home blocks can be reused by the assisted cores. -/
theorem concrete_donor_stock
    (small : width n R≤Y.restLabels.length/1000) :
    let D := homeDebits Y.restBlocks
    D.Nodup ∧
    (∀ e∈D,onPanel Y.restLabels e) ∧
    D.length≤Y.restLabels.length*(Y.restLabels.length/1000) ∧
    ∀ x,(targetsInto D Y.restLabels x).length≤width n R := by
  have hn := (List.nodup_append.mp Y.exception_separate).2.1
  have bn : Y.restBlocks.flatten.Nodup := Y.rest_blk_exact.symm ▸ hn
  have size : ∀ row∈Y.restBlocks,row.length≤width n R :=
    fun row r => Nat.le_of_eq (Y.rest_block_width row r)
  have top := home_debit_size bn _ size
  rw [Y.rest_blk_exact] at top
  exact ⟨home_debit_distinct bn,fun e h => Y.rest_blk_exact ▸ home_debit_support _ e h,
    Nat.le_trans top (Nat.mul_le_mul_left _ small),
    home_debit_degree bn _ _ size⟩

end BHPT.SmallCore.Regular.Layout
