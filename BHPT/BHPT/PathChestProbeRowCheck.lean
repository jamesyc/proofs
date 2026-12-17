module
public import BHPT.PathChestProbeRowStock

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {q : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {δ : Role→Rat} {z Δ : Rat}


def SignedWord (W : List (Site b)) : Prop :=
  W.length≤4 ∧ (W.map Prod.snd).Nodup

def rowPanel (D : DBook I L G j q) (W : List (Site b)) :=
  scan D.roster.templates (W.map (rowWire D))
    ((List.finRange j).filter (fun i => W.all (rowTerm L D.pending (freeWalls D) i)))

theorem row_nodup (D : DBook I L G j q) (i : Fin j)
    {W : List (Site b)} (h : SignedWord W) :
    (term (W.map (rowWire D)) i).Nodup := by
  apply from_terms
  apply (List.pairwise_map.mp h.2).imp
  intro a c e x p r
  obtain ⟨s,l⟩ := row_site p
  obtain ⟨t,k⟩ := row_site r
  exact e (position_eq (free_slot_token_inj (l.symm.trans k)).2)

theorem row_bound (D : DBook I L G j q) (j0 : j≤hostOrder b)
    {W : List (Site b)} (h : SignedWord W) (dp : 4≤d) :
    (rowPanel D W).Bound d := by
  apply bound ((List.nodup_finRange _).filter _)
  · exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange];exact j0)
  · rw [List.length_map]
    exact Nat.le_trans h.1 dp
  · omega
  · exact fun i _ => row_nodup D i h

theorem row_actual (D : DBook I L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (W : List (Site b)) :
    (rowPanel D W).actual P.choices =
      (FStock.guestCount (fun i => W.all (rowTerm L D.pending (afterWalls D P) i)):Rat) := by
  apply actual_filter
  intro i _
  rw [readAlive]
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [List.map_cons,List.all_cons]
    rw [rowShift,ih]
    grind only

end BHPT.PathCase.StageG
