module
public import BHPT.PathCaseFMenu

@[expose] public section

/-! A deterministic, literal error ledger for one F path menu.
Paid edges are removed from the actual E graph. Extra forbidden
sites include nothing implicit: the caller supplies the true used
guest sites and, during correction, the actual saturation list. -/

namespace BHPT.PathCase.PathMenu
open SmallCore

private theorem block_edits (good : Fin v→Bool) (ban : List (Fin v)) :
    edits (List.finRange v) good (fun x => good x && !decide (x∈ban)) ≤ ban.length := by
  unfold edits
  rw [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro x hx
  have h := (List.mem_filter.mp hx).2
  by_cases g : good x <;> by_cases b : x∈ban <;> simp [g,b] at h ⊢

private theorem const_sum_bound {α : Type} (L : List α) (f : α→Nat) (n : Nat)
    (h : ∀ a∈L, f a≤n) :
    (L.map f).sum≤L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have e := h a (by simp)
    have f := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem eligible_debits {k v : Nat} (G : Graph v) (Paid : List (Edge v))
    (good : Fin (k+1)→Fin v→Bool) (ban : List (Fin v))
    (d : Nat) (cap : ∀ x,edgeIncidence x Paid≤d) (i : Fin (k+1)) (Y : List (Fin v)) :
    (eligible G good i Y).length≤
      (eligible (GraphRemainder G Paid)
        (fun i x => good i x && !decide (x∈ban)) i Y).length+ban.length+Y.length*d := by
  let R := GraphRemainder G Paid
  let P : List ((Fin v→Bool) × (Fin v→Bool)) :=
    (good i,(fun x => good i x && !decide (x∈ban))) ::
      Y.map (fun y => (AdjBit G y,AdjBit R y))
  have flip {H : Graph v} (x y : Fin v) : AdjBit H x y=AdjBit H y x := by
    apply Bool.eq_iff_iff.mpr
    rw [adjBit_true,adjBit_true]
    exact ⟨H.adj_symm,H.adj_symm⟩
  have p₁ : condition (P.map Prod.fst)=(fun x => good i x&&Y.all (fun y => AdjBit G x y)) := by
    funext x
    simp only [P,condition,List.map_cons,List.all_cons,List.map_map,List.all_map,Function.comp_def]
    congr 1
    apply congrArg (List.all Y)
    funext y
    exact flip y x
  have p₂ : condition (P.map Prod.snd)=
      (fun x => (good i x&&!decide (x∈ban))&&Y.all (fun y => AdjBit R x y)) := by
    funext x
    simp only [P,condition,List.map_cons,List.all_cons,List.map_map,List.all_map,Function.comp_def]
    congr 1
    apply congrArg (List.all Y)
    funext y
    exact flip y x
  have h := (pattern_change (List.finRange v) P).1
  rw [p₁,p₂,List.countP_eq_length_filter,List.countP_eq_length_filter] at h
  have bd : (P.map fun t => edits (List.finRange v) t.1 t.2).sum≤ban.length+Y.length*d := by
    simp only [P,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
    refine Nat.add_le_add (block_edits _ _) (const_sum_bound Y _ _ ?_)
    intro y _
    exact Nat.le_trans (degree_edits G Paid y _ (List.nodup_finRange _)) (cap y)
  let n := (List.finRange v).filter (fun x => good i x && Y.all (fun y => AdjBit G x y))
  let m := (List.finRange v).filter (fun x => (good i x && !decide (x∈ban)) && Y.all (fun y => AdjBit R x y))
  change n.length ≤ m.length+_ at h
  change n.length ≤ m.length+ban.length+Y.length*d
  omega

end BHPT.PathCase.PathMenu

namespace BHPT.PathCase.FPattern
variable {v : Nat} (p : FPattern)

/-- Actual F pattern in the remaining physical graph, from menus on
the E graph and explicit loss bills. Fresh guest slots, actual sign
word, and fixed interiors are all part of the returned walk. -/
theorem select_after_debits (G : Graph v) (Paid : List (Edge v)) (ban : List (Fin v))
    (a : Fin 12→Fin v) (inj : ∀ x∈p.fixedList,∀ y∈p.fixedList,a x=a y→x=y)
    (free side : Fin v→Bool) (swap : Bool) (d : Nat) (cap : ∀ x,edgeIncidence x Paid≤d)
    (fixedSide : ∀ i∈p.fixedList,side (a i)=(p.side i != swap))
    (room : ∀ i∉p.fixedList,∀ Y : List (Fin v), Y.Nodup → Y.length≤2 →
        12+ban.length+2*d < (PathMenu.eligible G (p.legalFree free side swap) i Y).length) :
    ∃ R : Run (GraphRemainder G Paid) 11,
      (∀ i∈p.fixedList,R.site i=a i) ∧
      (∀ i∉p.fixedList,free (R.site i)=true ∧ R.site i∉ban) ∧
      (∀ i,side (R.site i)=(p.side i != swap)) := by
  let cur (x : Fin v) := free x && !decide (x∈ban)
  have law (i : Fin 12) (x : Fin v) :
      p.legalFree cur side swap i x=
        (p.legalFree free side swap i x && !decide (x∈ban)) := by
    unfold legalFree cur
    ac_rfl
  have goodRoom (i : Fin 12) (h : i∉p.fixedList) (Y : List (Fin v)) (A : Y.Nodup) (D : Y.length≤2) :
      12<(PathMenu.eligible (GraphRemainder G Paid) (p.legalFree cur side swap) i Y).length := by
    have q := PathMenu.eligible_debits G Paid (p.legalFree free side swap) ban d cap i Y
    have r := room i h Y A D
    have s := Nat.mul_le_mul_right d D
    have e : p.legalFree cur side swap =
        fun i x => p.legalFree free side swap i x && !decide (x∈ban) := funext (fun i => funext (law i))
    rw [e]
    let z := (PathMenu.eligible (GraphRemainder G Paid)
      (fun i x => p.legalFree free side swap i x && !decide (x∈ban)) i Y).length
    change _≤z+ban.length+Y.length*d at q
    change 12<z
    omega
  obtain ⟨R,hf,hn,hs⟩ := p.select_walk (GraphRemainder G Paid) a inj cur side swap fixedSide goodRoom
  refine ⟨R,hf,?_,hs⟩
  intro i hi
  have h := hn i hi
  simpa [cur] using h

end BHPT.PathCase.FPattern
