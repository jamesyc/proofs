module
public import BHPT.SmallCoreVizingRotate
public import BHPT.SmallCoreKempeEnds

@[expose] public section

/-! Vizing's actual extension: either rotate the complete fan directly,
or use the unique alternating component through the center and rotate
the appropriate prefix. No edge other than the selected hole is lost. -/
namespace BHPT.SmallCore.Coloring
open AtomPrep.PinMerge

private theorem missing_away {H : Graph w} {col : Edge w→Option (Fin k)}
    {a b c : Fin k} {root x : Fin w}
    (away : x∉component (kempeGraph H col a b) root) (old : missing H col x c) :
    missing H (kempeSwap H col a b root) x c := by
  intro e he hx
  rw [kempe_away he hx away]
  exact old e he hx

private theorem missing_unrelated {H : Graph w} {col : Edge w→Option (Fin k)}
    {a b c : Fin k} {root x : Fin w} (ac : c≠a) (bc : c≠b)
    (old : missing H col x c) :
    missing H (kempeSwap H col a b root) x c := by
  classical
  intro e he hx
  rw [kempe_at_vertex H col a b root he hx]
  split
  · unfold swapColor
    split <;> try simp [Ne.symm bc]
    split
    · simp [Ne.symm ac]
    · exact old e he hx
  · exact old e he hx

private theorem kempe_no_hole {H : Graph w} {col : Edge w→Option (Fin k)}
    {a b : Fin k} {root : Fin w} (e : Edge w) (old : col e≠none) :
    kempeSwap H col a b root e≠none := by
  classical
  unfold kempeSwap swapColor
  split <;> try exact old
  split <;> try simp
  split <;> try simp
  exact old

namespace Fan
variable {H : Graph w} {col : Edge w→Option (Fin k)} {center : Fin w} {hole : Edge w} {m : Nat}

def carry (F : Fan H col center hole m) (new : Edge w → Option (Fin k))
    (chain : ∀ i : Fin m,∃ c,new (F.edge i.succ)=some c ∧
      missing H new (tip center (F.edge i.castSucc)) c) : Fan H new center hole m :=
  ⟨F.edge,F.first,F.present,F.spoke,@F.distinct,chain⟩

/-- Swapping the center's component leaves all fan links good except
possibly the single link whose old spoke color was b. That link is
good exactly when its predecessor lies in the swapped component. -/
theorem switched_chain (F : Fan H col center hole m) (ok : proper H col)
    {a b : Fin k} (ha : missing H col center a) (ne : a≠b)
    (j : Fin m) (bj : col (F.edge j.succ)=some b)
    (i : Fin m)
    (visit : i=j → tip center (F.edge i.castSucc)∈component (kempeGraph H col a b) center) :
    ∃ c,kempeSwap H col a b center (F.edge i.succ)=some c ∧
      missing H (kempeSwap H col a b center) (tip center (F.edge i.castSucc)) c := by
  classical
  obtain ⟨c,ci,cm⟩ := F.chain i
  have ca : c≠a := fun eq => ha _ (F.present _) (F.spoke _) (eq ▸ ci)
  by_cases cb : c=b
  · have eq : F.edge i.succ=F.edge j.succ :=
      ok _ (F.present _) _ (F.present _) center (F.spoke _) (F.spoke _) b (cb ▸ ci) bj
    have src := F.distinct eq
    have ij : i=j := Fin.ext (by have h := congrArg (fun t : Fin (m+1) => t.val) src; simp at h; omega)
    have centerIn : center∈component (kempeGraph H col a b) center := mem_component.mpr (.same _)
    refine ⟨a,?_,(kempe_missing_inside ne (visit ij)).1.mpr (cb ▸ cm)⟩
    have samec : col (F.edge i.succ)=some b := cb ▸ ci
    rw [kempe_at_vertex H col a b center (F.present _) (F.spoke _),ite_eq_left centerIn,samec]
    simp [swapColor,ne.symm]
  · exact ⟨c, (kempe_outside_colors (fun h => ca (Option.some.inj (ci.symm.trans h)))
      (fun h => cb (Option.some.inj (ci.symm.trans h)))).trans ci,
      missing_unrelated ca cb cm⟩

theorem extend_by_swap (F : Fan H col center hole m) (ok : proper H col)
    {a b : Fin k} (ha : missing H col center a)
    (tail : missing H col (tip center (F.edge (Fin.last m))) b)
    (j : Fin m) (bj : col (F.edge j.succ)=some b) :
    ∃ new : Edge w→Option (Fin k),proper H new ∧ new hole≠none ∧
      ∀ e,col e≠none → new e≠none := by
  classical
  have ne : a≠b := fun eq => ha _ (F.present _) (F.spoke _) (eq.symm ▸ bj)
  let new := kempeSwap H col a b center
  let C := component (kempeGraph H col a b) center
  have cen : center∈C := mem_component.mpr (.same _)
  have fb : missing H new center b := (kempe_missing_inside ne cen).2.mpr ha
  have npr : proper H new := kempe_proper ok a b center
  have finish (s : Nat) (P : Fan H new center hole s)
      (tail : missing H new (tip center (P.edge (Fin.last s))) b) :
      ∃ out : Edge w→Option (Fin k),proper H out ∧ out hole≠none ∧
        ∀ e,col e≠none → out e≠none := by
    obtain ⟨c,hc⟩ := P.rotated_hole b
    exact ⟨P.recolor b,P.rotation_proper b npr fb tail,by rw [hc]; simp,
      fun e he => P.rotated_no_new_hole b e (kempe_no_hole e he)⟩
  by_cases enter : tip center (F.edge j.castSucc)∈C
  · have tailAway : tip center (F.edge (Fin.last m))∉C := by
      have jt : missing H col (tip center (F.edge j.castSucc)) b := by
        obtain ⟨c,hc,pr⟩ := F.chain j
        exact Option.some.inj (hc.symm.trans bj) ▸ pr
      have neTips : tip center (F.edge j.castSucc)≠tip center (F.edge (Fin.last m)) := by
        intro eq
        have a := F.tip_distinct eq
        have z := congrArg (fun t : Fin (m+1) => t.val) a
        simp at z
        omega
      exact fun h => two_missing_not_both ok (tip_end (F.spoke _)).2.symm
        (tip_end (F.spoke _)).2.symm neTips ha jt tail ⟨enter,h⟩
    let V := F.carry new (fun i => F.switched_chain ok ha ne j bj i (fun h => h.symm ▸ enter))
    exact finish m V (missing_away tailAway tail)
  · let P := F.truncate j.val (Nat.le_of_lt j.isLt)
    have preTail : missing H col (tip center (P.edge (Fin.last j.val))) b := by
      obtain ⟨c,hc,pr⟩ := F.chain j
      exact Option.some.inj (hc.symm.trans bj) ▸ pr
    have linked (i : Fin j.val) : ∃ c,new (P.edge i.succ)=some c ∧
        missing H new (tip center (P.edge i.castSucc)) c :=
      F.switched_chain ok ha ne j bj (i.castLE (Nat.le_of_lt j.isLt)) (fun eq => by
        have z := congrArg (fun t : Fin m => t.val) eq
        simp at z
        omega)
    let V := P.carry new linked
    exact finish j.val V (missing_away enter preTail)

end Fan

theorem extend_coloring (H : Graph w) (col : Edge w→Option (Fin k)) (ok : proper H col)
    (degree : ∀ x,H.degree x<k) (hole : Edge w) (hp : hole∈H.edges) (uncolored : col hole=none) :
    ∃ new : Edge w→Option (Fin k),proper H new ∧ new hole≠none ∧
      ∀ e,col e≠none → new e≠none := by
  obtain ⟨m,F,b,tail,direct | ⟨j,bj⟩⟩ :=
    close_fan H col hole.low hole uncolored hp (.inl rfl) degree
  · obtain ⟨c,hc⟩ := F.rotated_hole b
    exact ⟨F.recolor b,F.rotation_proper b ok direct tail,by rw [hc]; simp,F.rotated_no_new_hole b⟩
  · obtain ⟨a,ha⟩ := has_missing H col hole.low (degree _)
    exact F.extend_by_swap ok ha tail j bj

/-- Finite simple graphs have a full proper k-edge-coloring when every
degree is strictly below k (Vizing's upper bound). -/
theorem vizing (H : Graph w) (degree : ∀ x,H.degree x<k) :
    ∃ color : Edge w → Fin k, ∀ e∈H.edges,∀ f∈H.edges,∀ x,endpoint e x → endpoint f x →
      color e=color f → e=f := by
  classical
  have loop (L : List (Edge w)) (sub : L⊆H.edges)
      (col : Edge w→Option (Fin k)) (ok : proper H col) :
      ∃ out : Edge w→Option (Fin k),proper H out ∧
        (∀ e∈L,out e≠none) ∧ (∀ e,col e≠none → out e≠none) := by
    induction L generalizing col with
    | nil => exact ⟨col,ok,by simp,fun _ h => h⟩
    | cons e L ih =>
      have sub' : L⊆H.edges := fun _ h => sub (List.mem_cons_of_mem _ h)
      have step : ∃ new : Edge w→Option (Fin k),proper H new ∧
          new e≠none ∧ ∀ f,col f≠none → new f≠none := by
        by_cases h : col e=none
        · exact extend_coloring H col ok degree e (sub List.mem_cons_self) h
        · exact ⟨col,ok,h,fun _ z => z⟩
      obtain ⟨new,hn,fresh,old⟩ := step
      obtain ⟨out,ho,pay,keep⟩ := ih sub' new hn
      exact ⟨out,ho,fun f hf => (List.mem_cons.mp hf).elim (fun h => h.symm ▸ keep e fresh) (pay f),
        fun f hf => keep f (old f hf)⟩
  obtain ⟨col,ok,all,_⟩ := loop H.edges (fun _ h => h) (fun _ => none) (by simp [proper])
  have existsColor (e : Edge w) (he : e∈H.edges) : ∃ c,col e=some c := by
    cases h : col e with
    | none => exact (all e he h).elim
    | some c => exact ⟨c,rfl⟩
  have kPos (e : Edge w) : 0<k := Nat.lt_of_le_of_lt (Nat.zero_le _) (degree e.low)
  let color (e : Edge w) := if h : e∈H.edges then Classical.choose (existsColor e h) else ⟨0,kPos e⟩
  refine ⟨color,fun e he f hf x xe xf ec => ?_⟩
  have ec' : col e=some (color e) := by
    unfold color
    rw [dite_eq_left he]
    exact Classical.choose_spec (existsColor e he)
  have fc : col f=some (color f) := by
    unfold color
    rw [dite_eq_left hf]
    exact Classical.choose_spec (existsColor f hf)
  exact ok e he f hf x xe xf (color e) ec' (ec.symm ▸ fc)

end BHPT.SmallCore.Coloring
