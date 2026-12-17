module
public import BHPT.SmallCoreGreedyUpper

@[expose] public section

namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}

def inCell (C : List (Fin q)) (e : Move q) : Bool := decide (e.host∈C)

theorem cell_update (S : Fin q→Nat) (e : Move q) (C : List (Fin q)) (nd : C.Nodup) :
    mass C (update S e)=mass C S+(if e.host∈C then e.weight else 0) := by
  induction C with
  | nil => simp [mass]
  | cons x C ih =>
    have split := List.nodup_cons.mp nd
    have t := ih split.2
    by_cases hx : x=e.host
    · subst x
      simp [mass, update] at t ⊢
      have nope := split.1
      rw [ite_eq_right nope] at t
      omega
    · simp only [mass,List.map_cons,List.sum_cons,update,ite_eq_right hx,Nat.add_zero,
        List.mem_cons,show e.host≠x from Ne.symm hx,false_or] at *
      omega

theorem cell_final (S : Fin q→Nat) (L : List (Move q)) (C : List (Fin q)) (nd : C.Nodup) :
    mass C (final S L)=mass C S+weight (L.filter (inCell C)) := by
  induction L generalizing S with
  | nil => simp [final,weight,mass]
  | cons e L ih =>
    change mass C (final (update S e) L)=_
    rw [ih,cell_update _ _ _ nd]
    by_cases h : e.host∈C <;> simp [inCell,h,weight,mass] <;> omega

private theorem mass_subset_le {A B : List (Fin q)} (an : A.Nodup) (bn : B.Nodup)
    (sub : A⊆B) (f : Fin q→Nat) : mass A f≤mass B f := by
  have pe := Hall.perm_without bn an sub
  have total : mass (A++Hall.without B A) f=mass B f := (pe.map f).sum_nat
  simp only [mass,List.map_append,List.sum_append] at total ⊢
  omega

/-- The cell, rather than the whole host, pays the last placement. -/
theorem cell_upper {S : Fin q→Nat} {L : List (Move q)}
    (law : Legal S L) (C : List (Fin q)) (nd : C.Nodup) (floor jump cap : Nat)
    (small : ∀ e∈L,e.weight≤jump)
    (many : ∀ e∈L,e.host∈C→floor≤e.allowed.length)
    (menus : ∀ e∈L,e.host∈C→e.allowed.Nodup ∧ e.allowed⊆C)
    (within : mass C S+weight (L.filter (inCell C))<floor*(cap+1-jump))
    (x : Fin q) (xm : x∈C) (start : S x≤cap) : final S L x≤cap := by
  by_cases h : final S L x≤cap
  · exact h
  · exfalso
    obtain ⟨e,em,ex,last⟩ := law.lastRecipient x (by omega)
    have eh : e.host∈C := ex.symm ▸ xm
    have paid (y : Fin q) (ym : y∈e.allowed) : cap+1-jump≤final S L y := by
      have p := last y ym
      have sm := small e em
      omega
    have fee := DegreeLedger.sum_map_le e.allowed (fun _ => cap+1-jump) (final S L) paid
    change mass e.allowed (fun _ => cap+1-jump)≤mass e.allowed (final S L) at fee
    rw [mass_const] at fee
    have monotone := mass_subset_le (menus e em eh).1 nd (menus e em eh).2 (final S L)
    have scale := Nat.mul_le_mul_right (cap+1-jump) (many e em eh)
    rw [Nat.mul_comm e.allowed.length] at scale
    rw [cell_final _ _ _ nd] at monotone
    omega
end BHPT.SmallCore.RegularGreedy

namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}

/-- All genuine opportunities in the cell charge at most one overshoot
per cell label, and only genuinely unavailable opportunities are lost. -/
theorem cell_lower {S : Fin q→Nat} {L : List (Move q)}
    (law : Legal S L) (C : List (Fin q)) (nd : C.Nodup) (x : Fin q)
    (jumplimit omittedlimit target : Nat) (positive : 0<C.length)
    (small : ∀ e∈L,e.weight≤jumplimit)
    (menus : ∀ e∈L,x∈e.allowed→e.host∈C)
    (budget : weight ((L.filter (inCell C)).filter (fun e=> !allowedAt x e))≤omittedlimit)
    (total : C.length*(target+jumplimit)+omittedlimit≤weight (L.filter (inCell C))) :
    target≤final S L x := by
  let c := final S L x
  have cap := direct_ceiling law x
  have coveredCell : ∀ y,y∉C→covered L (allowedAt x) y=0 := by
    intro y yh
    have z (e : Move q) (h : e∈L) : ¬(allowedAt x e=true ∧ e.host=y) := by
      rintro ⟨h₁,rfl⟩
      exact yh (menus e h ((allowedAt_iff _ _).mp h₁))
    unfold covered bucket
    rw [List.filter_filter]
    have emp : (L.filter (fun e=> decide (e.host=y) && allowedAt x e))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e em
      have v := List.mem_filter.mp em
      exact z e v.1 ⟨(Bool.and_eq_true_iff.mp v.2).2,of_decide_eq_true (Bool.and_eq_true_iff.mp v.2).1⟩
    rw [emp]; rfl
  have each (y : Fin q) : covered L (allowedAt x) y≤if y∈C then c+jumplimit else 0 := by
    by_cases yc : y∈C
    · rw [ite_eq_left yc]
      by_cases sm : covered L (allowedAt x) y=0
      · simp [sm]
      · have p := covered_bound (allowedAt x) c jumplimit cap small y (by omega)
        omega
    · rw [ite_eq_right yc,coveredCell y yc]; exact Nat.le_refl _
  have sum := DegreeLedger.sum_map_le (List.finRange q) _ _ (fun y _ => each y)
  change mass (List.finRange q) _≤mass (List.finRange q) _ at sum
  rw [indicator_mass C nd] at sum
  have hit : (L.filter (inCell C)).filter (allowedAt x)=L.filter (allowedAt x) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e h
    cases ae : allowedAt x e
    · simp
    · have he : e.host∈C := menus e h ((allowedAt_iff _ _).mp ae)
      simp [inCell,he]
  have s := mass_split (L.filter (inCell C)) (allowedAt x) Move.weight
  change weight _+weight _=weight _ at s
  rw [hit] at s
  have a := covered_mass L (allowedAt x)
  have b := mass_split L (allowedAt x) Move.weight
  change weight _+omitted L (allowedAt x)=weight L at b
  by_cases good : target≤c
  · exact good
  · have bad := Nat.mul_lt_mul_of_pos_left (show c+jumplimit<target+jumplimit by omega) positive
    rw [Nat.mul_comm (c+jumplimit)] at sum
    omega
end BHPT.SmallCore.RegularGreedy
