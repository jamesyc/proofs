module
public import BHPT.PathChestProbeNeighbors

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}

open BHPT.SmallCore


def sideGood (s : Fin v→Bool) (x : Fin v) (b : Bool) (y : Fin v) :=
  (s x == s y) == b

noncomputable def amount (s : Fin v→Bool) (x : Fin v) (b : Bool) (G : Graph v) :=
  (PathMenu.eligible G (k:=0) (fun _ => sideGood s x b) 0 [x]).length

theorem amount_count (s : Fin v→Bool) (x : Fin v) (b : Bool) (G : Graph v) :
    amount s x b G = ((others x G.edges).filter (sideGood s x b)).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    ((other_nd x _ G.nodup).filter _)).mpr
  intro y
  change y∈PathMenu.eligible G (k:=0) (fun _ => sideGood s x b) 0 [x] ↔
    y∈(others x G.edges).filter (sideGood s x b)
  rw [PathMenu.mem_eligible,List.mem_filter,other_mem]
  change (sideGood s x b y=true ∧ ∀ z∈[x],G.Adj y z) ↔
    (G.Adj x y ∧ sideGood s x b y=true)
  constructor
  · intro h
    exact ⟨G.adj_symm (h.2 x (by simp)),h.1⟩
  · intro h
    exact ⟨h.2,by simpa using G.adj_symm h.1⟩

theorem stock_counts (s : Fin v→Bool) (x : Fin v) (G : Graph v) :
    signedStock s x G.edges =
      (amount s x true G:Int) - (amount s x false G:Int) := by
  rw [amount_count,amount_count]
  generalize G.edges = E
  induction E with
  | nil => simp [signedStock,others]
  | cons e L ih =>
    unfold signedStock others at ih ⊢
    unfold sideGood at ih ⊢
    by_cases a : x=e.low
    · by_cases p : s e.low=s e.high <;>
        simp [a,signedEndpoints,p] at ih ⊢ <;> omega
    by_cases b : x=e.high
    · by_cases p : s e.low=s e.high <;>
        simp [b,signedEndpoints,e.low_ne_high.symm,p,eq_comm (a:=s e.high)] at ih ⊢ <;> omega
    simpa [a,b,signedEndpoints] using ih

end Wire


end BHPT.PathCase.StageG
