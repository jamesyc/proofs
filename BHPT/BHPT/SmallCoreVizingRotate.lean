module
public import BHPT.SmallCoreVizingFan

@[expose] public section

/-! Shift a fan locally, then fill the terminal spoke with a color
missing at both its tip and center. Non-spoke colors remain untouched. -/
namespace BHPT.SmallCore.Coloring
namespace Fan

variable {H : Graph w} {col : Edge w→Option (Fin k)} {center : Fin w} {hole : Edge w} {m : Nat}
variable (F : Fan H col center hole m)

def shifted (lastColor : Fin k) : Fin (m+1) → Option (Fin k) :=
  Fin.lastCases (some lastColor) (fun i => col (F.edge i.succ))

noncomputable def recolor (lastColor : Fin k) (e : Edge w) : Option (Fin k) := by
  classical
  exact if h : ∃ i,F.edge i=e then F.shifted lastColor (Classical.choose h) else col e

theorem recolor_in (lastColor : Fin k) (i : Fin (m+1)) :
    F.recolor lastColor (F.edge i)=F.shifted lastColor i := by
  classical
  have h : ∃ j,F.edge j=F.edge i := ⟨i,rfl⟩
  have eq := F.distinct (Classical.choose_spec h)
  unfold recolor
  rw [dite_eq_left h,eq]

theorem recolor_out (lastColor : Fin k) (e : Edge w) (no : ¬∃ i,F.edge i=e) :
    F.recolor lastColor e=col e := by
  classical
  unfold recolor
  rw [dite_eq_right no]

theorem shift_source (lastColor : Fin k) (i : Fin (m+1)) {c : Fin k}
    (colored : F.shifted lastColor i=some c) :
    (i=Fin.last m ∧ c=lastColor) ∨
      ∃ j : Fin m,i=j.castSucc ∧ col (F.edge j.succ)=some c := by
  induction i using Fin.lastCases with
  | last =>
    simp only [shifted,Fin.lastCases_last,Option.some.injEq] at colored
    exact .inl ⟨rfl,colored.symm⟩
  | cast i =>
    exact .inr ⟨i,rfl,by simpa only [shifted,Fin.lastCases_castSucc] using colored⟩

theorem shifted_available (lastColor : Fin k)
    (new : missing H col (tip center (F.edge (Fin.last m))) lastColor)
    (i : Fin (m+1)) {c : Fin k} (colored : F.shifted lastColor i=some c) :
    missing H col (tip center (F.edge i)) c := by
  rcases F.shift_source lastColor i colored with ⟨rfl,rfl⟩ | ⟨j,rfl,old⟩
  · exact new
  · obtain ⟨d,paid,free⟩ := F.chain j
    have eq : d=c := Option.some.inj (paid.symm.trans old)
    exact eq ▸ free

theorem shifted_unique (lastColor : Fin k) (pr : proper H col) (free : missing H col center lastColor)
    {i j : Fin (m+1)} {c : Fin k} (hi : F.shifted lastColor i=some c)
    (hj : F.shifted lastColor j=some c) : i=j := by
  rcases F.shift_source lastColor i hi with ⟨ei,ec⟩ | ⟨u,ei,h⟩ <;>
    rcases F.shift_source lastColor j hj with ⟨ej,ec'⟩ | ⟨v,ej,h'⟩
  · exact ei.trans ej.symm
  · exact False.elim (free _ (F.present _) (F.spoke _) (ec ▸ h'))
  · exact False.elim (free _ (F.present _) (F.spoke _) (ec' ▸ h))
  · have e := F.distinct (pr _ (F.present _) _ (F.present _) center (F.spoke _) (F.spoke _) c h h')
    have hEq : u=v := Fin.ext (by have z := congrArg (fun t : Fin (m+1) => t.val) e; simp at z; omega)
    exact ei.trans (hEq ▸ ej.symm)

theorem shifted_external (lastColor : Fin k) (pr : proper H col)
    (free : missing H col center lastColor)
    (lastTip : missing H col (tip center (F.edge (Fin.last m))) lastColor)
    {i : Fin (m+1)} {e : Edge w} {x : Fin w} {c : Fin k}
    (external : ¬∃ j,F.edge j=e) (ep : e∈H.edges)
    (atFan : endpoint (F.edge i) x) (atExt : endpoint e x)
    (hc : F.shifted lastColor i=some c) (he : col e=some c) : False := by
  rcases all_ends (F.spoke i) atFan with rfl | rfl
  · rcases F.shift_source lastColor i hc with ⟨_,rfl⟩ | ⟨j,_,src⟩
    · exact free _ ep atExt he
    · have eq := pr _ (F.present _) _ ep _ (F.spoke _) atExt c src he
      exact external ⟨j.succ,eq⟩
  · exact F.shifted_available lastColor lastTip i hc _ ep atExt he

theorem rotation_proper (lastColor : Fin k) (pr : proper H col)
    (free : missing H col center lastColor)
    (lastTip : missing H col (tip center (F.edge (Fin.last m))) lastColor) :
    proper H (F.recolor lastColor) := by
  intro e he f hf x xe xf c ec fc
  classical
  by_cases E : ∃ i,F.edge i=e <;> by_cases Fm : ∃ i,F.edge i=f
  · obtain ⟨i,rfl⟩ := E
    obtain ⟨j,rfl⟩ := Fm
    rw [F.recolor_in] at ec fc
    exact congrArg F.edge (F.shifted_unique lastColor pr free ec fc)
  · obtain ⟨i,rfl⟩ := E
    rw [F.recolor_in] at ec
    rw [F.recolor_out lastColor _ Fm] at fc
    exact False.elim (F.shifted_external lastColor pr free lastTip Fm hf xe xf ec fc)
  · obtain ⟨i,rfl⟩ := Fm
    rw [F.recolor_in] at fc
    rw [F.recolor_out lastColor _ E] at ec
    exact False.elim (F.shifted_external lastColor pr free lastTip E he xf xe fc ec)
  · rw [F.recolor_out lastColor _ E] at ec
    rw [F.recolor_out lastColor _ Fm] at fc
    exact pr _ he _ hf _ xe xf _ ec fc

theorem rotated_hole (lastColor : Fin k) :
    ∃ c,F.recolor lastColor hole=some c := by
  have eq := congrArg (fun e => F.recolor lastColor e) F.first
  have start := eq.symm.trans (F.recolor_in lastColor 0)
  rw [start]
  by_cases hm : m=0
  · have eq : (0 : Fin (m+1))=Fin.last m := Fin.ext (by simp [hm])
    rw [eq]
    exact ⟨lastColor,Fin.lastCases_last⟩
  · let i : Fin m := ⟨0,by omega⟩
    have eq : (0 : Fin (m+1))=i.castSucc := Fin.ext rfl
    rw [eq]
    obtain ⟨c,pay,_⟩ := F.chain i
    exact ⟨c,by simpa only [shifted,Fin.lastCases_castSucc] using pay⟩

theorem rotated_no_new_hole (lastColor : Fin k) (e : Edge w) (filled : col e≠none) :
    F.recolor lastColor e≠none := by
  classical
  by_cases E : ∃ i,F.edge i=e
  · obtain ⟨i,rfl⟩ := E
    rw [F.recolor_in]
    induction i using Fin.lastCases with
    | last => simp [shifted]
    | cast i =>
      obtain ⟨c,hc,_⟩ := F.chain i
      simp [shifted,hc]
  · rw [F.recolor_out lastColor _ E]
    exact filled

end Fan
end BHPT.SmallCore.Coloring
