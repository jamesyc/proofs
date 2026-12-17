module
public import BHPT.SmallCoreExceptionalLightSingleRun
public import BHPT.SmallCoreSelectedRawSingleton

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster

theorem light_queries_bound {t w s μ k : Nat} {F : Type}
    (T : Tape (Option (LightMark t w)) F w k) (Q : List (Fin w))
    {B : Rat} (B0 : 0≤B) (pos : 0<s) (small : μ≤10009*s)
    (upper : ∀ x∈Q,∀ tr,T.run.Reached tr→
      ((T.score (lightTest s B B0 (LightMark.single x) false).val
        (lightTest s B B0 (LightMark.single x) false).box).observed tr).2*(11000*(s:Rat))≤(μ:Rat)+12*(s:Rat))
    (pair : ∀ x∈Q,∀ y∈Q,y≠x→∀ tr,T.run.Reached tr→
      ((T.score (lightTest s B B0 (LightMark.pair x y) false).val
        (lightTest s B B0 (LightMark.pair x y) false).box).observed tr).2*(11000*(s:Rat))≤(s:Rat)) :
    ∀ e∈light_queries Q s B B0,∀ tr,T.run.Reached tr→((T.score e.val e.box).observed tr).2≤2 := by
  have small₁ : (μ:Rat)+12*(s:Rat)≤2*(11000*(s:Rat)) := by
    simpa only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (show μ+12*s≤2*(11000*s) by omega)
  have small₂ : (s:Rat)≤2*(11000*(s:Rat)) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (show s≤2*(11000*s) by omega)
  intro e em tr reach
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (by decide : (0:Rat)<11000) (Rat.natCast_pos.mpr pos))
  rcases List.mem_append.mp em with single|both
  · rcases List.mem_append.mp single with left|right
    · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp left
      exact Rat.le_trans (upper x xm tr reach) small₁
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp right
    exact Rat.le_trans (upper x xm tr reach) small₁
  obtain ⟨x,xm,mem⟩ := List.mem_flatMap.mp both
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp mem
  obtain ⟨yq,neq⟩ := List.mem_filter.mp ym
  exact Rat.le_trans (pair x xm y yq (of_decide_eq_true neq) tr reach) small₂
end BHPT.SmallCore.Regular.Layout
