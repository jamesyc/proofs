module
public import BHPT.SmallCoreExternalCapacity
public import BHPT.SmallCoreCyclicPairRows

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs.Native
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

private theorem active_inj {x y : Fin (m+1)} (same : activeHost p x=activeHost p y) : x=y :=
  Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) same)

theorem regular_split : (Z.activeFringe++Z.chosen.regular.flatten).Perm (List.finRange (m+1)) := by
  have u := Z.original_labels
  have w := List.perm_append_comm (l₁:=Z.roster.debris) (l₂:=Z.chosen.regular.flatten)
  have v := (w.append_left Z.chosen.donors.flatten).append_left (excluded F m D)
  simp only [activeFringe,List.append_assoc] at u v ⊢
  exact v.trans u

theorem regular_nodup : Z.chosen.regular.flatten.Nodup :=
  (List.nodup_append.mp (Z.regular_split.nodup_iff.mpr (List.nodup_finRange _))).2.1

theorem local_nodup {B : List (Fin (m+1))} (bm : B∈Z.chosen.donors++Z.chosen.regular) : B.Nodup :=
  (List.pairwise_flatten.mp (List.nodup_append.mp Z.roster.distinct).1).1 _
    (Z.chosen.split.mem_iff.mp bm)

/-- Local coordinates are the actual original bin labels of the row. -/
def rowLoc (B : List (Fin (m+1))) (bm : B∈Z.chosen.donors++Z.chosen.regular) :
    Edge.Embedding (width n R) (m+1+p) where
  toFun i := activeHost p (B.get (Fin.cast (Z.row B bm).len.symm i))
  injective := by
    intro i j eq
    have values := active_inj (p:=p) eq
    apply Fin.ext
    exact (Z.local_nodup bm).eq_of_getElem_eq
      (Fin.cast (Z.row B bm).len.symm i).isLt (Fin.cast (Z.row B bm).len.symm j).isLt values

abbrev l := Z.chosen.regular.length

abbrev regBlock (i : Fin Z.l) : List (Fin (m+1)) := Z.chosen.regular.get i

theorem reg_mem (i : Fin Z.l) : Z.regBlock i∈Z.chosen.donors++Z.chosen.regular :=
  List.mem_append_right _ (List.get_mem _ _)

abbrev regRow (i : Fin Z.l) : Row G n R δ (Z.regBlock i) := Z.row _ (Z.reg_mem i)

def regLoc (i : Fin Z.l) : Edge.Embedding (width n R) (m+1+p) := Z.rowLoc _ (Z.reg_mem i)

theorem reg_addr_pairwise {i j : Fin Z.l} {u v : Fin (width n R)}
    (eq : (Z.regLoc i).toFun u=(Z.regLoc j).toFun v) : i=j := by
  apply layer_index Z.regular_nodup
    (u:=List.get_mem _ (Fin.cast (Z.regRow i).len.symm u))
  exact (active_inj (p:=p) eq).symm ▸ List.get_mem _ (Fin.cast (Z.regRow j).len.symm v)

theorem reg_addr_fringe (i : Fin Z.l) (u : Fin (width n R)) :
    (Z.regLoc i).toFun u∉Z.fringeLabels := by
  let y := (Z.regBlock i).get (Fin.cast (Z.regRow i).len.symm u)
  have flat : y∈Z.chosen.regular.flatten :=
    List.mem_flatten_of_mem (List.get_mem _ _) (List.get_mem _ _)
  intro hs
  change activeHost p y∈Z.fringeLabels at hs
  rcases List.mem_append.mp hs with ha|hp
  · obtain ⟨j,jm,eq⟩ := List.mem_map.mp ha
    have nd := Z.regular_split.nodup_iff.mpr (List.nodup_finRange _)
    exact (List.nodup_append.mp nd).2.2 j jm y flat (active_inj (p:=p) eq)
  · obtain ⟨z,_,eq⟩ := List.mem_map.mp hp
    have h := congrArg (fun x : Fin (m+1+p) => x.val) eq
    change (m+1)+z.val=y.val at h
    have lt := y.isLt
    omega

def regHosts (i : Fin Z.l) : List (Fin (m+1+p)) :=
  (List.finRange (width n R)).map (Z.regLoc i).toFun

theorem reg_hosts_length (i : Fin Z.l) : (Z.regHosts i).length=width n R := by
  simp [regHosts]

theorem mem_reg_hosts {i : Fin Z.l} {y : Fin (m+1+p)} :
    y∈Z.regHosts i ↔ ∃ u,(Z.regLoc i).toFun u=y := by
  simp [regHosts]

theorem reg_hosts_nd (i : Fin Z.l) : (Z.regHosts i).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne ((Z.regLoc i).injective eq)) (List.nodup_finRange _)

theorem cyc_other (l3 : 3≤Z.l) (i : Fin Z.l) :
    cycPred i≠i ∧ cycSucc i≠i ∧ cycPred i≠cycSucc i := by
  have lt := i.isLt
  refine ⟨fun eq => ?_, fun eq => ?_, fun eq => ?_⟩
  · have e := congrArg Fin.val eq
    unfold cycPred at e
    dsimp at e
    split at e <;> omega
  · have e := congrArg Fin.val eq
    unfold cycSucc at e
    dsimp at e
    split at e <;> omega
  · have e := congrArg Fin.val eq
    unfold cycPred cycSucc at e
    dsimp at e
    split at e <;> split at e <;> omega

def cycleHeads (i : Fin Z.l) : List (Fin (m+1+p)) :=
  Z.fringeLabels++(Z.regHosts (cycSucc i)++Z.regHosts (cycPred i))

theorem cycle_heads_length (i : Fin Z.l) : (Z.cycleHeads i).length=Z.allowance := by
  simp only [cycleHeads,allowance,List.length_append,reg_hosts_length]
  omega

theorem cycle_heads_nd (l3 : 3≤Z.l) (i : Fin Z.l) : (Z.cycleHeads i).Nodup := by
  refine List.nodup_append.mpr ⟨Z.fringe_nodup,
    List.nodup_append.mpr ⟨Z.reg_hosts_nd _,Z.reg_hosts_nd _,?_⟩,?_⟩
  · intro a ha b hb eq
    obtain ⟨u,eu⟩ := Z.mem_reg_hosts.mp ha
    obtain ⟨v,ev⟩ := Z.mem_reg_hosts.mp hb
    exact (Z.cyc_other l3 i).2.2 (Z.reg_addr_pairwise (ev.trans (eq.symm.trans eu.symm)))
  · intro a ha b hb eq
    subst b
    rcases List.mem_append.mp hb with hs|hp
    · obtain ⟨u,eu⟩ := Z.mem_reg_hosts.mp hs
      exact Z.reg_addr_fringe _ u (eu.symm ▸ ha)
    · obtain ⟨u,eu⟩ := Z.mem_reg_hosts.mp hp
      exact Z.reg_addr_fringe _ u (eu.symm ▸ ha)

theorem cycle_heads_outside (l3 : 3≤Z.l) (i : Fin Z.l)
    {y : Fin (m+1+p)} (hy : y∈Z.cycleHeads i) (u : Fin (width n R)) :
    y≠(Z.regLoc i).toFun u := by
  intro eq
  subst y
  rcases List.mem_append.mp hy with f|rest
  · exact Z.reg_addr_fringe i u f
  · rcases List.mem_append.mp rest with s|p
    · obtain ⟨v,e⟩ := Z.mem_reg_hosts.mp s
      exact (Z.cyc_other l3 i).2.1 (Z.reg_addr_pairwise e)
    · obtain ⟨v,e⟩ := Z.mem_reg_hosts.mp p
      exact (Z.cyc_other l3 i).1 (Z.reg_addr_pairwise e)

end BHPT.SmallCore.Regular.Layout
