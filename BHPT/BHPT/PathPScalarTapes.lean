module
public import BHPT.PathECanonicalGuest
public import BHPT.PathFReserveClock

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine TerminalMoments
variable {c d k : Nat} (U : Orders c d k)

def finishGraphRates : List Rat :=
  [U.finishTick, (3200*((U.v:Rat)*(U.v:Rat)))⁻¹,
    (2048*((U.v:Rat)*(U.w:Rat)))⁻¹]
def finishGraphTick := priceMeet 1 U.finishGraphRates

def dEdgeRates : List Rat :=
  [1/16, U.finishGraphTick/64,U.finishTick/64,U.eShapeTick/16,
    U.ePoolTick/(16*U.ePoolInv),12/((U.v:Rat)*(U.w:Rat))]
def dEdgeTick := priceMeet 1 U.dEdgeRates

def dCardRates : List Rat :=
  [U.fEdgeTick,U.finishGraphTick/4,U.finishTick/4,U.eShapeTick/4,
    U.ePoolTick/(8*U.ePoolInv)]
def dCardTick := priceMeet 1 U.dCardRates
def eCardTick := min U.finishTick (U.h:Rat)⁻¹

def oldERates : List Rat :=
  [U.eShapeTick/4,U.ePoolTick/(8*U.ePoolInv),U.finishTick/3]
def oldETick := priceMeet 1 U.oldERates

def rawCRates : List Rat :=
  [U.dBumpTick U.dEdgeTick/4800, U.oldETick/2800,U.finishGraphTick/360,
    U.fTick/40,U.eShapeTick/200,U.shortCoreFloor/46,U.ePoolInv⁻¹/104,(100*(U.v:Rat))⁻¹]
def rawCTick := priceMeet 1 U.rawCRates

theorem finishGraphTick_pos : 0<U.finishGraphTick := by
  have p := Rat.natCast_pos.mpr U.positive.2.1
  have q := Rat.natCast_pos.mpr U.positive.2.2.1
  unfold finishGraphTick
  apply price_meet_pos (by decide +kernel)
  intro r h
  simp only [finishGraphRates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact U.finishTick_positive
  · exact Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) (Rat.mul_pos p p))
  · exact Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) (Rat.mul_pos p q))

theorem dEdgeTick_pos : 0<U.dEdgeTick := by
  unfold dEdgeTick
  apply price_meet_pos (by decide +kernel)
  intro r h
  simp only [dEdgeRates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · exact Rat.mul_pos U.finishGraphTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.finishTick_positive (by decide +kernel)
  · exact Rat.mul_pos U.eShapeTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.ePoolTick_pos (Rat.inv_pos.mpr
      (Rat.mul_pos (by decide +kernel) U.ePoolInv_pos))
  · exact Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr (Rat.mul_pos
      (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1)))

theorem dCardTick_pos : 0<U.dCardTick := by
  unfold dCardTick
  apply price_meet_pos (by decide +kernel)
  intro r h
  simp only [dCardRates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact U.fEdgeTick_pos
  · exact Rat.mul_pos U.finishGraphTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.finishTick_positive (by decide +kernel)
  · exact Rat.mul_pos U.eShapeTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.ePoolTick_pos (Rat.inv_pos.mpr
      (Rat.mul_pos (by decide +kernel) U.ePoolInv_pos))

theorem eCardTick_pos : 0<U.eCardTick := by
  have f := U.finishTick_positive
  have h := Rat.inv_pos.mpr (Rat.natCast_pos.mpr U.menu_value.1)
  unfold eCardTick
  rw [Rat.min_def]
  split <;> assumption

theorem oldETick_pos : 0<U.oldETick := by
  unfold oldETick
  apply price_meet_pos (by decide +kernel)
  intro r h
  simp only [oldERates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact Rat.mul_pos U.eShapeTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.ePoolTick_pos (Rat.inv_pos.mpr
      (Rat.mul_pos (by decide +kernel) U.ePoolInv_pos))
  · exact Rat.mul_pos U.finishTick_positive (by decide +kernel)

theorem rawCTick_pos : 0<U.rawCTick := by
  unfold rawCTick
  apply price_meet_pos (by decide +kernel)
  intro r h
  simp only [rawCRates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Rat.mul_pos (U.dBump_positive U.dEdgeTick_pos) (by decide +kernel)
  · exact Rat.mul_pos U.oldETick_pos (by decide +kernel)
  · exact Rat.mul_pos U.finishGraphTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.fTick_pos (by decide +kernel)
  · exact Rat.mul_pos U.eShapeTick_pos (by decide +kernel)
  · exact Rat.mul_pos (Rat.inv_pos.mpr (Rat.mul_pos (by
      unfold shortSupportInv
      exact Rat.mul_pos (by decide +kernel) (Rat.mul_pos
        (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.1)))
      (Rat.mul_pos (Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1))
        (Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1))))) (by decide +kernel)
  · exact Rat.mul_pos (Rat.inv_pos.mpr U.ePoolInv_pos) (by decide +kernel)
  · exact Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.2.1))

def p2ETicks (b : Nat) : ETicks :=
  let N := (hostOrder b:Rat)
  let E := 40*U.rawCTick*N
  ⟨U.ePoolTick,U.dEdgeTick,70*E,U.dCardTick,U.eCardTick,U.finishTick,U.finishGraphTick*N,
    3*E*(b:Rat),3*E*(b:Rat),3*E,ratio (U.long b*U.long b) (hostOrder b),U.eClipTick⟩

def eStaticHeights (C j : Nat) :=
  max (pressureCut 4 U.eClipTick) (eRoomCutoff (U.poolAmpEdge 6 7)
    U.reserveMinimum U.eCardTick C j)

end BHPT.PathCase.StageG.Orders
