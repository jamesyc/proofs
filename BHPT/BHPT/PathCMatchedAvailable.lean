module
public import BHPT.PathCMatchedSweep

@[expose] public section

/-! The measured seven-path stock at a J₂ guest is the true list
after removing already paid IDs. The first pass expends at most
one crop from that row, irrespective of which eligible crop it chose. -/
namespace BHPT.PathCase.StageG.Sweep
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

def originalSevens (i : Fin m) : List (Fin (C i).count) :=
  (List.finRange (C i).count).filter (fun a => decide (originalLength (⟨i,a⟩ : CropAddress C)=7))

noncomputable def liveSevens (i : Fin m) : List (Fin (C i).count) := by
  classical
  exact (originalSevens (C:=C) i).filter (fun a => decide ((⟨i,a⟩ : CropAddress C)∉S.before))

theorem liveSevens_mem (i : Fin m) (a : Fin (C i).count) :
    a∈S.liveSevens i ↔ originalLength (⟨i,a⟩ : CropAddress C)=7 ∧ (⟨i,a⟩ : CropAddress C)∉S.before := by
  classical
  simp [liveSevens,originalSevens,and_comm]

theorem liveSevens_nd (i : Fin m) : (S.liveSevens i).Nodup := by
  classical
  exact ((List.nodup_finRange _).filter _).filter _

theorem liveSevens_supply (i : Fin m) (cap : Nat)
    (paid : column (S.before.map Sigma.fst) i≤cap) :
    (originalSevens (C:=C) i).length≤(S.liveSevens i).length+cap := by
  classical
  let whole := originalSevens (C:=C) i
  let spent := whole.filter (fun a => !decide ((⟨i,a⟩ : CropAddress C)∉S.before))
  let tagged := spent.map (fun a => (⟨i,a⟩ : CropAddress C))
  have nd : tagged.Nodup := List.pairwise_map.mpr (((List.nodup_finRange _).filter _).filter _ |>.imp
    (fun ne e => ne (eq_of_heq (Sigma.mk.inj (α:=Fin m) (β:=fun i => Fin (C i).count) e).2)))
  have e : (S.liveSevens i).length+spent.length=whole.length := by
    have h {α : Type} (W : List α) (f : α→Bool) :
        (W.filter f).length+(W.filter (fun x => !f x)).length=W.length := by
      induction W with
      | nil => rfl
      | cons a W ih => cases h : f a <;> simp_all <;> omega
    exact h _ _
  have sub : tagged⊆S.before.filter (fun a => a.1==i) := by
    intro z hz
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp hz
    exact List.mem_filter.mpr ⟨by
      have q := (List.mem_filter.mp h).2
      simpa using q,by simp⟩
  have debit := nd.length_le_of_subset sub
  simp only [tagged,List.length_map,←List.countP_eq_length_filter] at debit
  have priced : S.before.countP (fun a => a.1 == i)≤cap := by
    simpa only [column,List.countP_map,Function.comp_def] using paid
  have smaller : spent.length≤cap := Nat.le_trans debit priced
  change whole.length≤_
  omega

end BHPT.PathCase.StageG.Sweep
