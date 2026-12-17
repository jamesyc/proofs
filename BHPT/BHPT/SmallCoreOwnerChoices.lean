module
public import BHPT.SmallCoreForestRun
public import BHPT.SmallCoreFactor

@[expose] public section

/-! Actual legal owner lists for VL §1.1's diffuse block.
The cap and current-row exclusions are paid on the same concrete
history; each selected owner remains an original guest label. -/
namespace BHPT.SmallCore.DiffuseOwner
variable {a : Nat}

def degree (history : List (Fin a)) (x : Fin a) : Nat := (bucket history id x).length

def full (history : List (Fin a)) : List (Fin a) :=
  (List.finRange a).filter fun x => decide (2000≤degree history x)

theorem full_count (history : List (Fin a)) :
    2000*(full history).length≤history.length := by
  let F := full history
  have noDup : F.Nodup := (List.nodup_finRange _).filter _
  have accum := DegreeLedger.sum_map_le F (fun _ => 2000) (degree history) (fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2)
  rw [DegreeLedger.sum_map_const] at accum
  change 2000*F.length≤mass F (fun x => (bucket history id x).length) at accum
  rw [mass_bucket F noDup history id] at accum
  exact Nat.le_trans accum (List.length_filter_le _ _)

def recent (history : List (Fin a)) : List (Fin a) :=
  history.drop (history.length-history.length%8)

theorem recent_length (history : List (Fin a)) : (recent history).length≤7 := by
  unfold recent
  rw [List.length_drop]
  have h := Nat.mod_lt history.length (by decide : 0<8)
  omega

def choices (history : List (Fin a)) : List (Fin a) :=
  (List.finRange a).filter fun x => decide (degree history x<2000 ∧ x∉recent history)

theorem choices_mem (history : List (Fin a)) (x : Fin a) :
    x∈choices history ↔ degree history x<2000 ∧ x∉recent history := by simp [choices]

theorem choices_nodup (history : List (Fin a)) : (choices history).Nodup :=
  (List.nodup_finRange _).filter _

theorem choices_lower (b : Nat) (bMin : 10000≤b)
    (history : List (Fin (b/100))) (size : history.length≤8*b) :
    b/200≤(choices history).length := by
  let A := List.finRange (b/100)
  let F := A.filter (fun x => !decide (degree history x<2000 ∧ x∉recent history))
  have total : (choices history).length+F.length=b/100 := by
    have h := Graph.length_filter_split A (fun x => decide (degree history x<2000 ∧ x∉recent history))
    simpa only [A,F,choices,List.length_finRange] using h
  have contain : F⊆full history++recent history := by
    intro x hx
    have hh := (List.mem_filter.mp hx).2
    by_cases has : x∈recent history
    · exact List.mem_append_right _ has
    · have high : 2000≤degree history x := by
        by_cases h : degree history x<2000
        · simp [h,has] at hh
        · omega
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true high⟩)
  have H : F.Nodup := (List.nodup_finRange _).filter _
  have bound := H.length_le_of_subset contain
  rw [List.length_append] at bound
  have numFull := full_count history
  have numRecent := recent_length history
  omega

theorem extend_degree (history : List (Fin a)) (x y : Fin a) :
    degree (history++[x]) y=degree history y+(if x=y then 1 else 0) := by
  unfold degree bucket
  rw [List.filter_append,List.length_append]
  by_cases h : x=y <;> simp [h]

theorem extend_bounded (history : List (Fin a)) (x : Fin a) (legal : x∈choices history)
    (cap : ∀ y,degree history y≤2000) (y : Fin a) :
    degree (history++[x]) y≤2000 := by
  rw [extend_degree]
  by_cases h : x=y
  · subst y
    have before := ((choices_mem history x).mp legal).1
    simp [show degree history x+1≤2000 by omega]
  · simpa [h] using cap y

end BHPT.SmallCore.DiffuseOwner
