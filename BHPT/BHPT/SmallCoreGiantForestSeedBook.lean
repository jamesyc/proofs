module
public import BHPT.SmallCoreGiantForestChronology
public import BHPT.SmallCoreHighBankAvailability

@[expose] public section

namespace BHPT.SmallCore.HighPivotPlacement

variable {F : Family k} {cut w : Nat}
 {pivot : (i : Fin k)→Option (Fin (F i).order)}
 {roots : (i : Fin k)→Fin (F i).order} {Y₀ Y₁ : List (Fin w)}
 (P : HighPivotPlacement F cut pivot roots Y₀ Y₁) (fallback : Fin w)

theorem cross_seed_same_bin {i j : Fin k} (ne : j≠i)
    {v : Fin (F i).order} (vi : v∈seedLive F cut pivot i)
    {u : Fin (F j).order} (uj : u∈seedLive F cut pivot j)
    (eq : P.seedImage fallback i v=P.seedImage fallback j u) :
    P.bin j=P.bin i := by
  rcases (mem_seed_live i v).mp vi with vp|vh <;>
    rcases (mem_seed_live j u).mp uj with up|uh
  · rw [P.seed_at_pivot fallback vp,P.seed_at_pivot fallback up] at eq
    exact eq.symm
  · rw [P.seed_at_pivot fallback vp,P.seed_at_high fallback uh] at eq
    exact False.elim (P.separate i v vp (eq.symm ▸ P.donor.in_union ⟨⟨j,u⟩,uh⟩))
  · rw [P.seed_at_high fallback vh,P.seed_at_pivot fallback up] at eq
    exact False.elim (P.separate j u up (eq ▸ P.donor.in_union ⟨⟨i,v⟩,vh⟩))
  · rw [P.seed_at_high fallback vh,P.seed_at_high fallback uh] at eq
    exact False.elim (ne (congrArg (fun a => a.val.1) (P.donor.injective eq)).symm)

theorem seed_image_fringe (S : List (Fin w))
    (binIn : ∀ i x,pivot i=some x→P.bin i∈S) (highIn : Y₀++Y₁⊆S)
    {i : Fin k} {v : Fin (F i).order} (vi : v∈seedLive F cut pivot i) :
    P.seedImage fallback i v∈S := by
  rcases (mem_seed_live i v).mp vi with vp|vh
  · rw [P.seed_at_pivot fallback vp]; exact binIn i v vp
  · rw [P.seed_at_high fallback vh]; exact highIn (P.donor.in_union ⟨⟨i,v⟩,vh⟩)

end BHPT.SmallCore.HighPivotPlacement
