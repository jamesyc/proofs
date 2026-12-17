module
public import BHPT.SmallCoreAssistedNativePeelInput
public import BHPT.SmallCoreAssistedPanelOwnership

@[expose] public section

namespace BHPT.SmallCore.Assisted.PeelRun
variable {F : Fin w→Tree} {P : List (Fin w)} {U : List (Fin w)}

def removed : {L U : List (Fin w)} → {E : List (Edge w)} →
    PeelRun F P L U E→List (Fin w)
  | _,_,_,.stop _ => []
  | _,_,_,.remove x _ _ _ tail => x::tail.removed

theorem removed_partition {L : List (Fin w)} {E : List (Edge w)}
    (P : PeelRun F P L U E) (nd : L.Nodup) : (P.removed++U).Perm L := by
  induction P with
  | stop => simp [removed]
  | @remove L E D x hm star tip tail ih =>
    exact ((ih (nd.erase x)).cons x).trans (List.perm_cons_erase hm).symm

theorem removed_original {L : List (Fin w)} {E : List (Edge w)}
    (P : PeelRun F P L U E) : P.removed⊆L := by
  induction P with
  | stop => simp [removed]
  | @remove L E D x hm star tip tail ih =>
    intro y hit
    exact (List.mem_cons.mp hit).elim (fun a => a.symm ▸ hm) (fun h => List.erase_subset (ih h))

theorem future_count {L : List (Fin w)} {E : List (Edge w)}
    (S : PeelRun F P L U E) (nd : L.Nodup) :
    S.removed.length+U.length=L.length := by
  simpa only [List.length_append] using (S.removed_partition nd).length_eq

end BHPT.SmallCore.Assisted.PeelRun
