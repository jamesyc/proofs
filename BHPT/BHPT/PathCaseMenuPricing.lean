module
public import BHPT.PathCasePathQuotient

@[expose] public section

/-! A local common-neighbour observation prices the *whole* path
table, in any enumeration order. Injectivity removes at most the
true number of already installed points; all factors refer to
already fixed adjacent source roles. -/
namespace BHPT.PathCase.PathEnumeration
open BHPT.Coins BHPT.SmallCore

variable {u v : Nat} {F : Graph u} {G : Graph v} {W : Fin u→List (Fin v)}

theorem centers_nodup (a : Fin u) (P : List (Fin u×Fin v))
    (h : Good F G W P) : (frozenCenters F P a).Nodup := by
  unfold frozenCenters
  exact List.pairwise_map.mpr ((List.pairwise_map.mp h.uniqueHost).filter _)

theorem prefix_length (P : List (Fin u×Fin v)) (n : (P.map Prod.fst).Nodup) :
    P.length≤u := by
  have h := n.length_le_of_subset
    (show P.map Prod.fst⊆List.finRange u from fun a _ => List.mem_finRange a)
  simpa only [List.length_map,List.length_finRange] using h

namespace Schedule

theorem pricing_common (T : Schedule F G W) (w : Fin u→Rat) (d : Edge u→Rat)
    (l h : Rat) (l0 : 0≤l) (h0 : 0≤h)
    (w0 : ∀ a,0≤w a) (d0 : ∀ e,0≤d e)
    (pools : ∀ a,(W a).Nodup) (deg : ∀ a,F.degree a≤2)
    (raw : ∀ (a : Fin u) (P : List (Fin u×Fin v)),Good F G W P →
      a∉P.map Prod.fst → (frozenCenters F P a).Nodup → (frozenCenters F P a).length≤2 →
      l*price F w d a (P.map Prod.fst)+(u:Rat)≤
        ((common G (W a) (frozenCenters F P a)).length:Rat) ∧
      ((common G (W a) (frozenCenters F P a)).length:Rat)≤h*price F w d a (P.map Prod.fst)) :
    Pricing T w d l h := by
  let ok (A : List (Fin u)) (P : List (Fin u×Fin v)) :=
    Good F G W P ∧ (A++P.map Prod.fst).Nodup
  refine ⟨?_,l0,h0,⟨ok,⟨T.legal,T.positions⟩,?_,?_⟩⟩
  · intro a P
    unfold price
    apply Rat.mul_nonneg (w0 a)
    induction exposed F [a] P with
    | nil => change (0:Rat)≤1; decide
    | cons e L ih => exact Rat.mul_nonneg (d0 e) ih
  · intro a A P x z zx
    have n := List.nodup_cons.mp x.2
    exact ⟨x.1.grow F G W a (fun j => n.1 (List.mem_append_right _ j)) z zx,
      (List.perm_middle (a:=a) (l₁:=A) (l₂:=P.map Prod.fst)).nodup_iff.mpr x.2⟩
  · intro a A P x
    have n := List.nodup_cons.mp x.2
    have h1 := raw a P x.1 (fun j => n.1 (List.mem_append_right _ j))
      (centers_nodup a P x.1) (Nat.le_trans (frozenCenters_short F P a x.1.uniqueSource) (deg a))
    have r := legalChoices_bounds F G W pools a P
    have hi := Rat.natCast_le_natCast.mpr r.1
    have lo := Rat.natCast_le_natCast.mpr r.2
    rw [Rat.natCast_add] at lo
    have span := Rat.natCast_le_natCast.mpr (prefix_length P x.1.uniqueSource)
    exact ⟨by grind,Rat.le_trans hi h1.2⟩

end Schedule
end BHPT.PathCase.PathEnumeration
