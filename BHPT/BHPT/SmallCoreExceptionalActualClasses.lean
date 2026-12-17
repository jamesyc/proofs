module
public import BHPT.SmallCoreExceptionalAuxiliaryPrefix
public import BHPT.SmallCoreExceptionalPowerRates

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev ActualAux {U : List (Fin (m+1+p))} :=
  AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
    (U.length+Z.exceptionPassive.length) p (10^30)

/-- Use the actual maximal peel, original family and core budget to
choose the common heavy/light source class. The same roster feeds the
auxiliary choice and the later selected placement. -/
theorem native_auxiliary_classes {U : List (Fin (m+1+p))} {D₀ : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ M : Z.ActualAux (U:=U),
      (∀ x (hx : x∈U),∃ heavy : Bool,∀ u∈(M.original x hx).roster,
        largeSite U.length (tipCount (Z.exceptionalFamily x) u)=heavy) ∧
      (∀ x (hx : x∈U),10000*U.length≤mass (M.original x hx).roster
        (tipCount (Z.exceptionalFamily x))) := by
  have un : U.Nodup := (List.nodup_append.mp ((List.nodup_append.mp Z.exception_separate).1.sublist
    (peel.remain_sublist_native.append_right _))).1
  obtain ⟨b0,tiny,Ktiny,room,_,_,_⟩ := Z.small_concrete_rates peel.remain un sc thin passiveSmall
  have profile := Z.exceptional_profile sc ok peel.remain
  have gain : ∀ x (hx : x∈U),
      ∃ S : EligibleSource (Z.exceptionalFamily x) n (coreBudget n R) (10^50)
        (U.length+Z.exceptionPassive.length),
      ∃ heavy : Bool,∀ u∈S.roster,
        largeSite U.length (tipCount (Z.exceptionalFamily x) u)=heavy := by
    intro x hx
    obtain ⟨sz,size,cores,cedges⟩ := profile x hx
    exact eligible_after_peel peel hx n (coreBudget n R) (10^50)
      sz size b0 cores cedges (by omega) Ktiny
      (fun u => largeSite U.length (tipCount (Z.exceptionalFamily x) u))
  let original (x : Fin (m+1+p)) (hx : x∈U) := Classical.choose (gain x hx)
  let M : Z.ActualAux (U:=U) := AuxMenu.from_original original
  refine ⟨M,fun x hx => Classical.choose_spec (gain x hx),?_⟩
  intro x hx
  have weight := (M.original x hx).weight
  unfold panelOrder at room
  rw [List.length_append] at room
  omega

end BHPT.SmallCore.Regular.Layout
