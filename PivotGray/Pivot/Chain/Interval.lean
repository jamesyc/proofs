module
public import Pivot.Chain.Network

/-!
# End labels under interval projection

The two rows used at the extremes of the exterior traversal are pure
left and pure right. In the latter every exterior trajectory has the
same destination, so the step crossing the cut becomes a prescribed
exit (or a prescribed closing step).
-/
@[expose] public section
namespace Pivot

variable {k m n : Nat}

/-- The last coordinate, with its bound explicit. -/
def lastPos (n : Nat) (h : 0 < n) : Fin n := ⟨n-1, by omega⟩

theorem lastPos_spec (h : 0 < n) : (lastPos n h).val + 1 = n := by
  simp only [lastPos]; omega

theorem lastPos_unique {i : Fin n} (h : 0 < n) : i.val + 1 = n ↔ i = lastPos n h := by
  simp only [Fin.ext_iff,lastPos]
  omega

theorem left_lo (i : Fin k) :
    leftHead (i.castAdd m) = (leftHead i).map (Fin.castAdd m) := by
  by_cases h : 0 < i.val
  · simp [leftHead,h]
  · simp [leftHead,h]

theorem right_lo (i : Fin k) (h : i.val + 1 < k) :
    rightHead (i.castAdd m) = some ((⟨i.val+1,h⟩ : Fin k).castAdd m) := by
  simp [rightHead, show i.val + 1 < k + m by omega]

theorem right_lo_last (i : Fin k) (h : i.val + 1 = k) (hm : 0 < m) :
    rightHead (i.castAdd m) = some ((⟨0,hm⟩ : Fin m).natAdd k) := by
  simp [rightHead,h,hm]

theorem right_hi (j : Fin m) :
    rightHead (j.natAdd k) = (rightHead j).map (Fin.natAdd k) := by
  by_cases h : j.val + 1 < m
  · have ht : k + j.val + 1 < k + m := by omega
    simp [rightHead,h,Nat.add_assoc]
  · have ht : ¬k + j.val + 1 < k + m := by omega
    simp [rightHead,h,ht]

theorem left_hi (j : Fin m) (h : 0 < j.val) :
    leftHead (j.natAdd k) = some ((⟨j.val-1, by omega⟩ : Fin m).natAdd k) := by
  simp [leftHead, show 0 < k + j.val by omega, Fin.ext_iff]
  omega

theorem left_hi_first (j : Fin m) (h : j.val = 0) (hk : 0 < k) :
    leftHead (j.natAdd k) = some ((lastPos k hk).castAdd m) := by
  simp [leftHead,h,hk,lastPos]

theorem outside_left_hi (j : Fin m) :
    (interval k m).outside (leftHead (j.natAdd k)) = leftHead j := by
  by_cases h : 0 < j.val
  · rw [left_hi j h]
    exact ((interval k m).outside_hi _).trans (by simp [leftHead,h])
  · by_cases hk : 0 < k
    · rw [left_hi_first j (by omega) hk]
      exact ((interval k m).outside_lo _).trans (by simp [leftHead,h])
    · have h' : k = 0 := by omega
      simp [leftHead,h',h]

theorem outside_right_hi (j : Fin m) :
    (interval k m).outside (rightHead (j.natAdd k)) = rightHead j := by
  rw [right_hi]
  cases rightHead j with
  | none => rfl
  | some i => exact (interval k m).outside_hi i

namespace Line

variable (G : Line (k+m)) {l r : State (k+m)}

theorem ext_left (hl : Left G l) :
    Left (G.exterior (interval k m)) (l ∘ Fin.natAdd k) := by
  intro j
  refine ⟨(hl _).1,?_⟩
  change (interval k m).outside (G.head (j.natAdd k) (l (j.natAdd k))) = _
  rw [(hl _).2,outside_left_hi]

theorem ext_right (hr : Right G r) :
    Right (G.exterior (interval k m)) (r ∘ Fin.natAdd k) := by
  intro j
  refine ⟨(hr _).1,?_⟩
  change (interval k m).outside (G.head (j.natAdd k) (r (j.natAdd k))) = _
  rw [(hr _).2,outside_right_hi]

theorem ext_forward (hr : Forward G r) :
    Forward (G.exterior (interval k m)) (r ∘ Fin.natAdd k) := by
  intro j hj
  have h := hr (j.natAdd k) (by simp only [Fin.val_natAdd]; omega)
  refine ⟨h.1,?_⟩
  change (interval k m).outside (G.head (j.natAdd k) (r (j.natAdd k))) = _
  rw [h.2,outside_right_hi]

theorem int_left (hl : Left G l) (y : State m) :
    Left (G.interior (interval k m) y) (l ∘ Fin.castAdd m) := by
  intro i
  refine ⟨(hl _).1,?_⟩
  change (interval k m).resolve (G.fixed _ y) (G.head (i.castAdd m) (l (i.castAdd m))) = _
  rw [(hl _).2,left_lo]
  cases leftHead i with
  | none => exact Split.resolve_none _ _
  | some j => exact Split.resolve_lo _ _ j

theorem int_forward (hr : Forward G r) (y : State m) :
    Forward (G.interior (interval k m) y) (r ∘ Fin.castAdd m) := by
  intro i hi
  have h := hr (i.castAdd m) (by simp only [Fin.val_castAdd]; omega)
  refine ⟨h.1,?_⟩
  change (interval k m).resolve (G.fixed _ y) (G.head (i.castAdd m) (r (i.castAdd m))) = _
  rw [h.2,right_lo i hi]
  exact (Split.resolve_lo _ _ _).trans (by simp [rightHead,hi])

/-- Replace the last label of the prefix by an already available true exit. -/
def turn (r : State (k+m)) (e : Nat) (i : Fin k) :=
  if i.val + 1 = k then e else r (i.castAdd m)

theorem int_right_exit (hr : Forward G r) (hk : 0 < k) {e : Nat}
    (exit : Exit G ((lastPos k hk).castAdd m) e) (y : State m) :
    Right (G.interior (interval k m) y) (turn (k := k) (m := m) r e) := by
  intro i
  by_cases hi : i.val + 1 = k
  · have he := (lastPos_unique hk).mp hi
    subst i
    rw [turn,ite_eq_left hi]
    refine ⟨exit.1,?_⟩
    change (interval k m).resolve (G.fixed _ y)
      (G.head ((lastPos k hk).castAdd m) e) = _
    rw [exit.2,Split.resolve_none]
    simp [rightHead,hi]
  · rw [turn,ite_eq_right hi]
    exact int_forward G hr y i (by omega)

/-- The last exterior step goes to this target. -/
def FinalHead (G : Line (k+m)) (r : State (k+m)) (z : Option (Fin k)) : Prop :=
  ∀ j : Fin m, j.val + 1 = m → r (j.natAdd k) ∈ G.labels (j.natAdd k) ∧
    G.head (j.natAdd k) (r (j.natAdd k)) = z.map (Fin.castAdd m)

theorem final_sink (hr : Right G r) :
    FinalHead (k := k) (m := m) G r none := by
  intro j hj
  refine ⟨(hr _).1,?_⟩
  rw [(hr _).2,right_hi]
  simp [rightHead,hj]

theorem final_closing (hr : Closing G r) (hk : 0 < k) :
    FinalHead (k := k) (m := m) G r (some ⟨0,hk⟩) := by
  intro j hj
  have h := hr (j.natAdd k) (by simp only [Fin.val_natAdd]; omega)
  refine ⟨h.1,?_⟩
  rw [h.2]
  rfl

theorem ext_final (hr : Forward G r) {z : Option (Fin k)}
    (last : FinalHead (k := k) (m := m) G r z) :
    Right (G.exterior (interval k m)) (r ∘ Fin.natAdd k) := by
  intro j
  by_cases h : j.val + 1 < m
  · exact ext_forward G hr j h
  · obtain ⟨mem,he⟩ := last j (by omega)
    refine ⟨mem,?_⟩
    change (interval k m).outside (G.head (j.natAdd k) (r (j.natAdd k))) = _
    rw [he]
    have jh : rightHead j = none := by simp [rightHead,h]
    rw [jh]
    cases z with
    | none => rfl
    | some i => exact (interval k m).outside_lo i

theorem final_trace (hr : Forward G r) {z : Option (Fin k)}
    (last : FinalHead (k := k) (m := m) G r z) (j : Fin m) :
    (interval k m).Trace (G.fixed (interval k m) (r ∘ Fin.natAdd k))
      (some (j.natAdd k)) z := by
  suffices ∀ d, ∀ t : Fin m, m - t.val ≤ d →
      (interval k m).Trace (G.fixed (interval k m) (r ∘ Fin.natAdd k))
      (some (t.natAdd k)) z from this m j (by omega)
  intro d
  induction d with
  | zero => intro t; omega
  | succ d ih =>
    intro t ht
    apply Split.Trace.next (j := t)
    change (interval k m).Trace _ (G.head (t.natAdd k) (r (t.natAdd k))) _
    by_cases h : t.val + 1 < m
    · rw [(hr _ (by simp only [Fin.val_natAdd]; omega)).2,right_hi]
      simp only [rightHead,h,dite_true,Option.map_some]
      apply ih
      simp; omega
    · rw [(last t (by omega)).2]
      cases z with
      | none => exact .sink
      | some i => exact .here i

theorem final_projection (hr : Forward G r) {z : Option (Fin k)}
    (last : FinalHead (k := k) (m := m) G r z) (v : Option (Fin (k+m))) :
    (interval k m).resolve (G.fixed (interval k m) (r ∘ Fin.natAdd k)) v =
      v.bind (Fin.addCases some (fun _ => z)) := by
  cases v with
  | none => exact Split.resolve_none _ _
  | some i =>
    cases i using Fin.addCases with
    | left i =>
      rw [Option.bind_some,Fin.addCases_left]
      exact Split.resolve_lo _ _ _
    | right j =>
      rw [Option.bind_some,Fin.addCases_right]
      exact Split.resolve_eq _ _ (final_trace G hr last j)

theorem int_final (hr : Forward G r) {z : Option (Fin k)} (hm : 0 < m)
    (last : FinalHead (k := k) (m := m) G r z) (i : Fin k) (hi : i.val + 1 = k) :
    let P := G.interior (interval k m) (r ∘ Fin.natAdd k)
    let u := r ∘ Fin.castAdd m
    u i ∈ P.labels i ∧ P.head i (u i) = z := by
  have h := hr (i.castAdd m) (by simp only [Fin.val_castAdd]; omega)
  refine ⟨h.1,?_⟩
  change (interval k m).resolve _ (G.head (i.castAdd m) (r (i.castAdd m))) = _
  rw [h.2,right_lo_last i hi hm]
  exact Split.resolve_eq _ _ (final_trace G hr last _)

theorem int_right_final (hr : Right G r) (hm : 0 < m) :
    Right (G.interior (interval k m) (r ∘ Fin.natAdd k)) (r ∘ Fin.castAdd m) := by
  intro i
  by_cases hi : i.val + 1 < k
  · exact int_forward G (fun x _ => hr x) _ i hi
  · have h := int_final G (fun x _ => hr x) hm (final_sink G hr) i (by omega)
    exact ⟨h.1,h.2.trans (by simp [rightHead,hi])⟩

theorem int_close_final (hr : Forward G r) (hc : Closing G r) (hm : 0 < m)
    (hk : 0 < k) :
    Closing (G.interior (interval k m) (r ∘ Fin.natAdd k)) (r ∘ Fin.castAdd m) := by
  intro i hi
  exact int_final G hr hm (final_closing G hc hk) i hi

end Line
end Pivot
