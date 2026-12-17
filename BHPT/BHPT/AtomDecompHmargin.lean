module
public import BHPT.AtomDecompGstage

@[expose] public section

/-! Pin mass at the true uncut schedule. For S one may decide which
exceptional guests to skip only after observing the skeleton assignment.
For P the count uses the original bare stock, not just the reserve pool. -/
namespace BHPT.AtomPrep
open Decomp

namespace AnchorTopology
variable {T : Tree} {K : Nat} (D : AnchorTopology T K)

def pinSites := D.hubs.flatMap D.pins

theorem pin_sum : D.pinSites.length=(D.hubs.map (fun p => (D.pins p).length)).sum := by
  simp only [pinSites,List.length_flatMap]

theorem Sound.pin_room (h : D.Sound) {r} (a : r∈D.skeleton) {X : List (Fin T.order)}
    (d : X.Nodup) (root : r∉X) (free : ∀ x∈X,x∉D.pinSites) :
    D.pinSites.length+X.length≤T.size := by
  have nd := List.nodup_append.mp (h.old_nodup D)
  have clean : (r :: (D.pinSites ++ X)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_append.mpr ⟨nd.2.1,d,?_⟩⟩
    · intro m
      rcases List.mem_append.mp m with p|p
      · exact nd.2.2 _ a _ p rfl
      · exact root p
    · intro x u y v eq
      exact free _ v (eq ▸ u)
  have sub : r :: (D.pinSites ++ X) ⊆ List.finRange T.order := fun _ _ => List.mem_finRange _
  have count := clean.length_le_of_subset sub
  rw [List.length_cons,List.length_append,List.length_finRange] at count
  have := T.order_eq_size_add_one
  omega

theorem Sound.tips_and_pins (h : D.Sound) {r} (a : r∈D.skeleton) :
    D.pinSites.length+D.terminal.length≤T.size :=
  h.pin_room D a h.terminalsDistinct
    (fun m => h.terminalFree _ m (List.mem_append_left _ (List.mem_append_left _ a)))
    (fun _ m p => h.terminalFree _ m (List.mem_append_left _ (List.mem_append_right _ p)))

end AnchorTopology

namespace AtomDecomposition
variable {g K : Nat} {F : Family g} (D : AtomDecomposition F K)

def pinMass := Series (fun i => (D i).pinSites.length)

theorem sum_rows (L : List (List Nat)) : (L.map List.sum).sum=L.flatten.sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.sum_append,ih]

theorem pin_identity : D.pinMass =
    ((List.finRange g).flatMap (fun i => (D i).hubs.map (fun p => ((D i).pins p).length))).sum := by
  simp only [pinMass,Series,AnchorTopology.pin_sum,List.flatMap,←sum_rows,
    List.finRange,List.map_ofFn,Function.comp_def]

end AtomDecomposition

namespace Decomp
variable {g n K c w l : Nat} {F : Family g}

/-- Losing all capacity in a set of rows at cost one host length
each. The exceptional list itself need not be free of repetitions. -/
theorem series_skip (f : Fin g→Nat) (bad : List (Fin g)) (M : Nat) (cap : ∀ i,f i≤M) :
    Series f ≤ Series (fun i => if i∈bad then 0 else f i)+bad.length*M := by
  let E := List.finRange g
  let mask := fun i => decide (i∈bad)
  have d : (E.filter mask).Nodup := (List.nodup_finRange _).filter _
  have sub : E.filter mask ⊆ bad := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have e : Series (fun i => if i∈bad then M else 0) = (E.filter mask).length*M := by
    rw [←DegreeLedger.count_eq_length_filter,Nat.mul_comm]
    change _=M*SmallCore.mass E (fun i => if mask i then 1 else 0)
    rw [←SmallCore.mass_scale]
    have same : (fun i => if i∈bad then M else 0) =
        (fun i => M*(if mask i then 1 else 0)) := by
      funext i
      by_cases m : i∈bad <;> simp [mask,m]
    rw [same]
    simp only [SmallCore.mass,Series,E,List.finRange,List.map_ofFn,Function.comp_def]
  have h := series_le f (fun i => (if i∈bad then 0 else f i)+(if i∈bad then M else 0)) (by
    intro i
    by_cases m : i∈bad <;> simp [m,cap])
  rw [series_add,e] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ (d.length_le_of_subset sub)) _)

theorem group_cost (s : NormalStock n F) : g*hostOrder n≤6*hostBudget n := by
  have h := s.upper
  have h' : g≤6*n := by have p := s.positive; unfold hostOrder at h;omega
  rw [hostBudget,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h'

namespace Stage
variable (S : Stage F K w l (hostOrder n))

theorem capacity_bound (s : NormalStock n F) (i) : S.capacity i≤hostOrder n := by
  apply Nat.le_trans _ (s.within i)
  let E := (S.plans i).usableParents
  have d : E.Nodup := (show (S.plans i).supply.Nodup from nd _).filter _
  have sub : E ⊆ List.finRange (F i).order := fun _ _ => List.mem_finRange _
  change E.length≤(F i).order
  simpa only [List.length_finRange] using d.length_le_of_subset sub

theorem capacity_lower (s : NormalStock n F) (pos : 0<c) (big : 1944*c≤w)
    (stock : hostBudget n≤162*c*leafStock F) : hostBudget n≤324*c*Series S.capacity := by
  have narrow : g*hostOrder n≤w*leafStock F := by
    have p := Nat.le_trans (group_cost s) (Nat.mul_le_mul_left 6 stock)
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at p
    exact Nat.le_trans p (Nat.mul_le_mul_right _ (show 6*162*c≤w by omega))
  have t := S.family_stock
  rw [Nat.mul_assoc 4,Nat.mul_assoc 4] at t
  have u : w*leafStock F≤w*(2*Series S.capacity) := by
    rw [Nat.mul_left_comm]
    omega
  have p := Nat.le_of_mul_le_mul_left u (by omega)
  apply Nat.le_trans stock
  apply Nat.le_trans (Nat.mul_le_mul_left _ p)
  rw [Nat.mul_left_comm,←Nat.mul_assoc,←Nat.mul_assoc 2 162]
  exact Nat.le_refl _

theorem pin_and_tips (s : NormalStock n F) (C : S.Crops) :
    S.uncut.pinMass + Series (fun i => (S.result C i).terminal.length) ≤ hostBudget n := by
  rw [←s.full,AtomDecomposition.pinMass,totalEdges,←series_add]
  apply series_le
  intro i
  have a : (S.plans i).root∈(S.result C i).skeleton :=
    (S.plans i).R.skel_of_seed _ _ (List.mem_cons_self ..)
  exact (S.sound C i).tips_and_pins _ a

theorem before_crop (s : NormalStock n F) : S.uncut.pinMass+Series S.capacity ≤ hostBudget n := by
  obtain ⟨C,_,e⟩ := S.take_each S.capacity (fun _ => Nat.le_refl _)
  have h := S.pin_and_tips s C
  rwa [funext e] at h

theorem margin (s : NormalStock n F) (pos : 0<c) (big : 1944*c≤w)
    (stock : hostBudget n≤162*c*leafStock F) :
    hostBudget n ≤ 324*c*(hostBudget n-S.uncut.pinMass) :=
  Nat.le_trans (S.capacity_lower s pos big stock)
    (Nat.mul_le_mul_left _ (by have := S.before_crop s;omega))

theorem crop_after (s : NormalStock n F) (pos : 0<c) (big : 1944*c≤w)
    (stock : hostBudget n≤162*c*leafStock F)
    (bad : List (Fin g)) (few : 648*c*bad.length≤n)
    (q : Nat) (small : 648*c*q≤hostBudget n) :
    ∃ C : S.Crops, S.Regular C ∧ Series (fun i => (S.result C i).terminal.length)=q ∧
      ∀ i∈bad,(S.result C i).terminal=[] := by
  let cap := fun i => if i∈bad then 0 else S.capacity i
  have lower : q≤Series cap := by
    have h := Nat.mul_le_mul_left 2 (S.capacity_lower s pos big stock)
    have x := Nat.mul_le_mul_left (648*c) (series_skip S.capacity bad _ (S.capacity_bound s))
    rw [Nat.mul_add,←Nat.mul_assoc (648*c)] at x
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at h
    change 2*hostBudget n ≤ 648*c*Series S.capacity at h
    have cost : 648*c*bad.length*hostOrder n ≤ hostBudget n := Nat.mul_le_mul_right _ few
    change _ ≤ 648*c*Series cap+_ at x
    apply Nat.le_of_mul_le_mul_left _ (show 0<648*c by omega)
    omega
  obtain ⟨m,b,e⟩ := series_restrict cap q lower
  have t (i) : m i≤S.capacity i := by
    apply Nat.le_trans (b i)
    unfold cap
    split <;> omega
  obtain ⟨C,r,h⟩ := S.take_each m t
  refine ⟨C,r,(congrArg Series (funext h)).trans e,?_⟩
  intro i x
  have a := b i
  rw [show cap i=0 from ite_eq_left x] at a
  exact List.eq_nil_of_length_eq_zero ((h i).trans (Nat.eq_zero_of_le_zero a))

end Stage
end Decomp
end BHPT.AtomPrep
