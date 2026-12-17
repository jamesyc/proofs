module
public import BHPT.PathChestLoadApplied

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


open BHPT.AtomPrep.PinMerge

theorem paid_quote (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1)
    (τ0 : 0<τ) (τ1 : τ≤1) (h0 : 0≤h) (e0 : 0≤e)
    (hc : h≤τ/8) (ec : e≤τ/8) (E0 : 0≤E)
    (pos : ∀ b,0<matchingBit (1-h) b)
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E)
    (slack : ∀ x,(∀ a,x≠jobToken a) → baseLoad T w x≤1-τ)
    (jobs : ∀ a b,Box (atomRawMass (table T ω b) a (rawWeight T w ω (1-h) b)-1) e)
    (units : ∀ x,(∀ a,x≠jobToken a) → ω x=true →
      Box ((1-h)*rowStock (initial (atomChoiceHypergraph (table T ω true))) x
        (rawWeight T w ω (1-h) true)-baseLoad T w x) e)
    (degree : ∀ t∈T,∀ x,count t.2.edges (fun a => backupTouches a x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0)) :
    TapePrice T w h e ω := by
  have room := reserve_ordinary_room τ h e τ0 τ1 h0 e0 hc ec
  have pay := (after_sampling R τ h e E τ0 τ1 h0 e0 hc ec E0 pos amp slack ω
    jobs units degree).1
  exact ⟨room.2.1,room.1,h0,e0,R.nonnegative,unit,
    fun x => by rw [baseLoad,←unit_normalization T w unit]; exact R.degree x,
    pay.nonnegative,fun i => jobs i true,units,pay.degree⟩

end BHPT.PathCase.StageG
