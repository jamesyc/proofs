module
public import BHPT.SmallCoreKempeSurplus

@[expose] public section

namespace BHPT.SmallCore.Coloring

noncomputable def balanceScore (H : Graph w) (col : Edge w→Option (Fin k)) : Nat :=
  ((List.finRange k).map (fun c => colorCount H col c*colorCount H col c)).sum

private theorem split_two_score {k : Nat} (u : Fin k→Nat) {a b : Fin k} (ne : a≠b) :
    ((List.finRange k).map u).sum = u a+u b+
      ((maskForest (List.finRange k) [a,b]).map u).sum := by
  let L := maskForest (List.finRange k) [a,b]
  have d : (a::b::L).Nodup := by
    have ld := maskForest_nodup (R:=List.finRange k) (banned:=[a,b]) (List.nodup_finRange k)
    rw [List.nodup_cons,List.nodup_cons]
    exact ⟨fun h => (List.mem_cons.mp h).elim ne
        (fun hh => (mem_maskForest.mp hh).2 List.mem_cons_self),
      fun h => (mem_maskForest.mp h).2 (List.mem_cons_of_mem _ List.mem_cons_self),ld⟩
  have per : (a::b::L).Perm (List.finRange k) := by
    apply (List.perm_ext_iff_of_nodup d (List.nodup_finRange k)).mpr
    intro c
    constructor
    · intro _; exact List.mem_finRange c
    · intro cn
      by_cases h : c∈([a,b] : List (Fin k))
      · exact List.mem_append_left L h
      · exact List.mem_append_right [a,b] (mem_maskForest.mpr ⟨cn,h⟩)
  have eqSum {A B : List (Fin k)} (pm : A.Perm B) : (A.map u).sum=(B.map u).sum := by
    induction pm with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap => simp only [List.map_cons,List.sum_cons]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have s := eqSum per
  simpa [L,Nat.add_assoc] using s.symm

theorem kempe_outside_count (H : Graph w) (col : Edge w→Option (Fin k))
    {a b c : Fin k} (ca : c≠a) (cb : c≠b) (r : Fin w) :
    colorCount H (kempeSwap H col a b r) c=colorCount H col c := by
  unfold colorCount colorGraph
  change (H.edges.filter (fun e => decide (kempeSwap H col a b r e=some c))).length=
    (H.edges.filter (fun e => decide (col e=some c))).length
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have out (o : Option (Fin k)) : swapColor a b o=some c↔o=some c := by
    unfold swapColor
    by_cases ha : o=some a
    · simp [ha,ca.symm,cb.symm]
    · by_cases hb : o=some b
      · rw [ite_eq_right ha,ite_eq_left hb,hb]
        simp [ca.symm,cb.symm]
      · simp [ha,hb]
  unfold kempeSwap
  split
  · exact out (col e)
  · exact Iff.rfl

theorem kempe_uncolored (H : Graph w) (col : Edge w→Option (Fin k)) (a b : Fin k)
    (r : Fin w) (e : Edge w) : kempeSwap H col a b r e=none↔col e=none := by
  classical
  unfold kempeSwap swapColor
  split
  · split
    · simp_all
    · split <;> simp_all
  · rfl

private theorem squares_reduce (A B C D : Nat) (ca : C+1=A) (bd : D=B+1)
    (apart : B+1<A) : C*C+D*D<A*A+B*B := by
  subst A D
  have expandC : (C+1)*(C+1)=C*C+C+C+1 := by
    simp [Nat.add_mul,Nat.mul_add,Nat.add_assoc]
  have expandB : (B+1)*(B+1)=B*B+B+B+1 := by
    simp [Nat.add_mul,Nat.mul_add,Nat.add_assoc]
  rw [expandC,expandB]
  omega

theorem balance_improves {H : Graph w} {col : Edge w→Option (Fin k)}
    (ok : proper H col) {a b : Fin k} (gap : colorCount H col b+1<colorCount H col a) :
    ∃ r, balanceScore H (kempeSwap H col a b r)<balanceScore H col := by
  have ne : a≠b := by
    intro eq
    subst b
    omega
  obtain ⟨r,h⟩ := surplus_component (show colorCount H col b<colorCount H col a by omega)
  let L := component (kempeGraph H col a b) r
  let A := ((colorGraph H col a).induce L).edges.length
  let B := ((colorGraph H col b).induce L).edges.length
  let q := kempeSwap H col a b r
  change B<A at h
  have unit : A=B+1 := by
    have hx := (component_color_balance ok ne r).1
    change A≤B+1 at hx
    omega
  have budget := colorCount_kempe_cut H col ne r
  change colorCount H col a+B=colorCount H q a+A ∧
    colorCount H col b+A=colorCount H q b+B at budget
  have before := budget.1
  have after := budget.2
  have cost := squares_reduce _ _ _ _ (show colorCount H q a+1=colorCount H col a by omega)
    (show colorCount H q b=colorCount H col b+1 by omega) gap
  refine ⟨r,?_⟩
  change balanceScore H q<balanceScore H col
  unfold balanceScore
  rw [split_two_score _ ne,split_two_score _ ne]
  have untouched : ((maskForest (List.finRange k) [a,b]).map
      (fun c => colorCount H q c * colorCount H q c)).sum =
      ((maskForest (List.finRange k) [a,b]).map
      (fun c => colorCount H col c * colorCount H col c)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c cm
    have h := (mem_maskForest.mp cm).2
    have eq := kempe_outside_count H col (c:=c) (a:=a) (b:=b)
      (fun e => h (e.symm ▸ (List.mem_cons_self : a∈[a,b])))
      (fun e => h (e.symm ▸ (List.mem_cons_of_mem _ List.mem_cons_self : b∈[a,b]))) r
    change colorCount H q c=colorCount H col c at eq
    rw [eq]
  rw [untouched]
  omega

/-- Rebalance a proper partial coloring without coloring any previously
uncolored edge or uncoloring any previously colored edge. -/
theorem equitable_partial {H : Graph w} {col : Edge w→Option (Fin k)}
    (valid : proper H col) :
    ∃ final : Edge w→Option (Fin k), proper H final ∧
      (∀ e,final e=none↔col e=none) ∧
      ∀ a b,colorCount H final a≤colorCount H final b+1 := by
  classical
  let works (col : Edge w→Option (Fin k)) : Prop :=
    ∃ final : Edge w→Option (Fin k), proper H final ∧
      (∀ e,final e=none↔col e=none) ∧
      ∀ a b,colorCount H final a≤colorCount H final b+1
  suffices every : ∀ n (c : Edge w→Option (Fin k)), balanceScore H c=n→proper H c→works c by
    exact every _ col rfl valid
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c sc vc
    by_cases eq : ∀ a b,colorCount H c a≤colorCount H c b+1
    · exact ⟨c,vc,fun _ => Iff.rfl,eq⟩
    · have witness : ∃ a b,colorCount H c b+1<colorCount H c a := by
        apply Classical.byContradiction
        intro bad
        exact eq (fun a b => Nat.le_of_not_gt (fun h => bad ⟨a,b,h⟩))
      obtain ⟨a,b,ha⟩ := witness
      obtain ⟨r,better⟩ := balance_improves vc ha
      rw [sc] at better
      obtain ⟨fin,good,domain,bal⟩ := ih _ better _ rfl (kempe_proper vc a b r)
      exact ⟨fin,good,fun e => (domain e).trans (kempe_uncolored H c a b r e),bal⟩

end BHPT.SmallCore.Coloring
