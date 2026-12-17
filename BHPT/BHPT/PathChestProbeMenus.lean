module
public import BHPT.PathChestProbeEdgePayment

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


def rays (g j : Nat) (A : List (Fin v)) : List (Wire v g j (Fin v)) :=
  A.map fun x => spoke g j x id fun h => h

theorem ray_clean (g j : Nat) {A : List (Fin v)} (n : A.Nodup) (i : Fin v) :
    (term (rays g j A) i).Nodup := by
  apply from_terms
  apply n.imp
  intro x y ne t u w
  change line g j x i=some t at u
  change line g j y i=some t at w
  have p := two_lines u w
  grind only

noncomputable def menu (S : Fin j → AtomTemplate v g) (G : Graph v)
    (good : Fin v→Bool) (A : List (Fin v)) :=
  scan S (rays g j A) (PathMenu.eligible G (k:=0) (fun _ => good) 0 A)

theorem menu_bound (G : Graph v) (good : Fin v→Bool) {A : List (Fin v)}
    (n : A.Nodup) (l : A.length≤d) (dp : 1≤d) :
    (menu S G good A).Bound d :=
  bound ((List.nodup_finRange _).filter _)
    (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange];exact Nat.le_refl _))
    (by simpa only [rays,List.length_map] using l)
    dp (fun i _ => ray_clean g j n i)

theorem flip (G : Graph v) (x y : Fin v) :
    AdjBit G y x = AdjBit G x y :=
  Bool.eq_iff_iff.mpr (by rw [adjBit_true,adjBit_true];exact ⟨G.adj_symm,G.adj_symm⟩)

theorem ray_point (P : List (AtomChoice S)) (G : Graph v) (i x : Fin v) :
    AdjBit (GraphRemainder G (P.flatMap AtomChoice.edges)) i x =
      (AdjBit G i x && alive P i (spoke g j x id (fun h => h))) := by
  rw [flip _ x i,flip G x i]
  exact paid_spoke (y:=id) (inj:=fun h=>h) P G x i

end Wire


end BHPT.PathCase.StageG
