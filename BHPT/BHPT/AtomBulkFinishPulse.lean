module
public import BHPT.AtomBulkFinishErasure

@[expose] public section

/-! # What the actual source must know at exposure

For all roles posted at one primary source, the direct-predecessor
list is the very same list. Its veto can be taken outside the entire
sum. This is not true of the secondary veto; the latter was charged
as a deletion and never used to choose the centered observable.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}


structure BulkPulse (D : AtomDecomposition F K) (i : Fin g) (v : Nat) where
  raw : Fin (F i).order → Fin v → Rat
  veto : Trace v → Prop

namespace BulkPulse
variable (P : BulkPulse D i v)
open scoped Classical in
noncomputable def read (label : Fin (F i).order→Fin v) (z : Fin (F i).order) (u : Fin v) : Rat :=
  if P.veto (((D i).direct z).map label) then P.raw z u else 0

def Priced (w : Fin (F i).order→Nat) (C : Rat) :=
  ∀ z u,Box (P.raw z u) ((w z:Rat)*C)

theorem charged {w C} (h : P.Priced w C) (label z u) :
    Box (P.read label z u) ((w z:Rat)*C) := by
  have b := h z u
  unfold read
  split
  · exact b
  have l := b.1; have r := b.2
  constructor <;> grind

end BulkPulse
namespace BulkBoard
variable (B : BulkBoard R v c)

theorem primary_list (early : B.Earlier)
    {a} (m : a∈D.atGuest i) {z} (w : z∈R.roster i .primary [] a) (u : Fin v) :
    u∈B.prior a ↔ u∈((D i).direct z).map (B.label i) := by
  rw [show B.prior=R.prior B.label from early,R.mem_prior,List.mem_map]
  have hi : (D.job a).1=i := B.here m
  subst i
  rw [R.roster_here,R.primary_iff] at w
  constructor
  · rintro ⟨p,q,h⟩
    have eq : p=z := by
      obtain ⟨_,rfl⟩ := w
      obtain ⟨_,rfl⟩ := q
      rfl
    rw [eq] at h
    exact h
  · exact fun h => ⟨z,w,h⟩

end BulkBoard
namespace BulkReport
variable {B : BulkBoard R v c} (T : BulkReport B i)

noncomputable def unmasked (a) (x : B.Idx a) (u : Fin v) :=
  T.weight a x * (T.item a x).increment [] (R.ExceptionalPrimary a) u

noncomputable def pulse : BulkPulse D i v where
  raw := R.sitePost B.label B.slots B.edges i .primary [] (fun a x _ => T.unmasked a x)
  veto P := priorFar (rosterHome B.bank.roster) B.reach P T.targets

theorem fixed_envelope (cost : D.Costed w N limit) (dom : D.Recrop U) :
    T.pulse.Priced (U.fixedTest i []) T.peak := by
  have cap : R.Priced B.label B.slots B.edges i .primary []
      (fun a x _ => T.unmasked a x) T.peak := by
    intro a _ z _ x u
    change Box (T.unmasked a x u) _
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(B.job a).siteWeight x)) T.peak0
    have nil : Box 0 (((B.job a).siteWeight x:Rat)*T.peak) := ⟨by grind,q⟩
    by_cases hz : T.width a x=0
    · rw [unmasked,T.zero hz,Rat.zero_mul]; exact nil
    have b := (T.item a x).centered B.supply B.rate B.bank.probability u
    rw [BulkDemand.bound,(T.caps a x hz).1] at b
    unfold unmasked BulkDemand.increment
    split
    · exact ((T.bounded a x).mul b).weaken
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (T.small a x)) T.peak0)
    rw [Rat.mul_zero]
    exact nil
  exact dom.sitePost_box cost R B.label B.slots B.edges i .primary [] _ T.peak T.peak0 cap

open scoped Classical in
theorem unmasked_at (early : B.Earlier) {a} (m : a∈D.atGuest i) {z}
    (w : z∈R.roster i .primary [] a) (x u) :
    T.correction a x u=if T.pulse.veto (((D i).direct z).map (B.label i))
      then T.unmasked a x u else 0 := by
  by_cases zero : T.width a x=0
  · simp only [unmasked,correction,T.zero zero,Rat.zero_mul,ite_self]
  have eh : (T.item a x).past (B.prior a) ↔ T.pulse.veto (((D i).direct z).map (B.label i)) := by
    unfold BulkDemand.past
    rw [(T.caps a x zero).1]
    exact ⟨fun h t l => h t ((B.primary_list early m w t).mpr l),
      fun h t l => h t ((B.primary_list early m w t).mp l)⟩
  have no : (T.item a x).past [] := fun _ h => False.elim (List.not_mem_nil h)
  by_cases enough : (T.item a x).past (B.prior a)
  · rw [ite_eq_left (eh.mp enough)]
    simp only [correction,unmasked,BulkDemand.increment,no,enough]
  rw [ite_eq_right (fun h => enough (eh.mpr h))]
  simp only [correction,BulkDemand.increment,enough,and_false,ite_false,Rat.mul_zero]

theorem at_prefix (early : B.Earlier) (z u) :
    T.post z u=T.pulse.read (B.label i) z u := by
  rw [post,BulkPulse.read]
  by_cases keep : T.pulse.veto (((D i).direct z).map (B.label i))
  · rw [ite_eq_left keep]
    rw [AtomDecomposition.Expansion.sitePost,R.post_at]
    change _=R.post i .primary [] _ z
    rw [R.post_at]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a m
    apply congrArg List.sum
    apply List.map_congr_left
    intro t w
    by_cases q : z=t
    · subst t
      simp only [decide_eq_true_eq,ite_true]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      exact (T.unmasked_at early m w x u).trans (ite_eq_left keep)
    simp only [q,decide_eq_true_eq,ite_false]
  rw [ite_eq_right keep,AtomDecomposition.Expansion.sitePost,R.post_at]
  have zero {ι : Type} (s : List ι) (f : ι→Rat) (h : ∀ t∈s,f t=0) : (s.map f).sum=0 := by
    rw [List.map_congr_left (g:=fun _ => 0) h,rat_sum_const,Rat.mul_zero]
  apply zero
  intro a m
  apply zero
  intro t w
  by_cases q : z=t
  · subst t
    simp only [decide_eq_true_eq,ite_true]
    apply zero
    intro x _
    exact (T.unmasked_at early m w x u).trans (ite_eq_right keep)
  simp only [q,decide_eq_true_eq,ite_false]

theorem at_old (early : B.Earlier) (z) (h : (D i).direct z=[]) (u) :
    T.post z u=T.pulse.raw z u := by
  rw [T.at_prefix early,BulkPulse.read,h,List.map_nil,ite_eq_left (show T.pulse.veto [] from fun _ m => False.elim (List.not_mem_nil m))]

end BulkReport
end BHPT.AtomPrep.PinMerge
