module
public import BHPT.TerminalMoments
public import BHPT.CoinTests
public import BHPT.BinaryCounts

@[expose] public section

namespace BHPT.TerminalMoments

open Coins Binary
variable {v g : Nat} {y x : Fin v} {i : Fin g}

/-- All witness assignments at one fixed task use a genuine edge from the
task's tail, an original unmatched request guest, and a different tip. -/
structure Candidate (y : Fin v) (i : Fin g) (x : Fin v) where
  term : Term v g
  differentGuest : i≠term.guest
  differentTip : x≠term.tip
  sameTail : (term.edge.low=y ∧ term.edge.high=term.tip) ∨
    (term.edge.high=y ∧ term.edge.low=term.tip)
  weight : Rat
  nonneg : 0≤weight

def Candidate.key (t : Candidate y i x) : Fin g×Fin v := (t.term.guest,t.term.tip)

def Candidate.test (t : Candidate y i x) : TestTerm (Address v g) :=
  ⟨t.term.witnessBits i x,t.weight,t.nonneg⟩

def Candidate.affected (a : Address v g) (T : List (Candidate y i x)) : List (Candidate y i x) :=
  T.filter (fun t => t.test.inspects a)

theorem edge_dep {t : Candidate y i x} {e : Edge v}
    (h : Sum.inl e∈t.test.bits.map Prod.fst) : e=t.term.edge := by
  simpa [Candidate.test,Term.witnessBits,Term.assignmentBits] using h

theorem slot_dep {t : Candidate y i x} {j : Fin g} {z : Fin v}
    (h : Sum.inr (j,z)∈t.test.bits.map Prod.fst) :
    (j=t.term.guest ∧ z=t.term.tip) ∨ (j=i ∧ z=t.term.tip) ∨ (j=t.term.guest ∧ z=x) := by
  simpa [Candidate.test,Term.witnessBits,Term.assignmentBits] using h

theorem tip_from_edge {s t : Candidate y i x} (eq : s.term.edge=t.term.edge) :
    s.term.tip=t.term.tip := by
  rcases s.sameTail with ⟨sl,sh⟩|⟨sh,sl⟩ <;>
    rcases t.sameTail with ⟨tl,th⟩|⟨th,tl⟩ <;> rw [eq] at sl sh
  · exact sh.symm.trans th
  · exact False.elim (t.term.edge.low_ne_high (sl.trans th.symm))
  · exact False.elim (t.term.edge.low_ne_high (tl.trans sh.symm))
  · exact sl.symm.trans tl

private theorem size_when_fixed_tip (T U : List (Candidate y i x))
    (nd : (T.map Candidate.key).Nodup) (sub : U ⊆ T) (unique : U.Nodup)
    (fix : ∀ s∈U, ∀ t∈U, s.term.tip=t.term.tip) :
    U.length≤g := by
  have h := injective_image_le U (List.finRange g) (fun t => t.term.guest) unique
    (fun hs ht eq => eq_of_nodup_key T Candidate.key nd (sub hs) (sub ht)
      (Prod.ext eq (fix _ hs _ ht))) (fun t _ => List.mem_finRange t.term.guest)
  simpa using h

private theorem size_when_fixed_guest (T U : List (Candidate y i x))
    (nd : (T.map Candidate.key).Nodup) (sub : U ⊆ T) (unique : U.Nodup)
    (fix : ∀ s∈U, ∀ t∈U, s.term.guest=t.term.guest) :
    U.length≤v := by
  have h := injective_image_le U (List.finRange v) (fun t => t.term.tip) unique
    (fun hs ht eq => eq_of_nodup_key T Candidate.key nd (sub hs) (sub ht)
      (Prod.ext (fix _ hs _ ht) eq)) (fun t _ => List.mem_finRange t.term.tip)
  simpa using h

theorem edge_capped (T : List (Candidate y i x)) (nd : (T.map Candidate.key).Nodup)
    (e : Edge v) : (Candidate.affected (.inl e) T).length≤g := by
  have unique := List.Pairwise.of_map Candidate.key
    (fun _ _ h q => h (congrArg Candidate.key q)) nd
  apply size_when_fixed_tip T _ nd (List.filter_sublist.subset) (unique.filter _)
  intro s hs t ht
  have h₁ := edge_dep (TestTerm.inspects_iff.mp (List.mem_filter.mp hs).2)
  have h₂ := edge_dep (TestTerm.inspects_iff.mp (List.mem_filter.mp ht).2)
  exact tip_from_edge (h₁.symm.trans h₂)

theorem cross_guest_capped (T : List (Candidate y i x)) (nd : (T.map Candidate.key).Nodup)
    (z : Fin v) : (Candidate.affected (.inr (i,z)) T).length≤g := by
  have unique := List.Pairwise.of_map Candidate.key
    (fun _ _ h q => h (congrArg Candidate.key q)) nd
  have tip (t : Candidate y i x) (h : t∈Candidate.affected (.inr (i,z)) T) :
      t.term.tip=z := by
    have q := slot_dep (TestTerm.inspects_iff.mp (List.mem_filter.mp h).2)
    rcases q with b|b|b
    · exact False.elim (t.differentGuest b.1)
    · exact b.2.symm
    · exact False.elim (t.differentGuest b.1)
  exact size_when_fixed_tip T _ nd (List.filter_sublist.subset) (unique.filter _)
    (fun s hs t ht => (tip s hs).trans (tip t ht).symm)

theorem cross_tip_capped (T : List (Candidate y i x)) (nd : (T.map Candidate.key).Nodup)
    (j : Fin g) : (Candidate.affected (.inr (j,x)) T).length≤v := by
  have unique := List.Pairwise.of_map Candidate.key
    (fun _ _ h q => h (congrArg Candidate.key q)) nd
  have guest (t : Candidate y i x) (h : t∈Candidate.affected (.inr (j,x)) T) :
      t.term.guest=j := by
    have q := slot_dep (TestTerm.inspects_iff.mp (List.mem_filter.mp h).2)
    rcases q with b|b|b
    · exact False.elim (t.differentTip b.2)
    · exact False.elim (t.differentTip b.2)
    · exact b.1.symm
  exact size_when_fixed_guest T _ nd (List.filter_sublist.subset) (unique.filter _)
    (fun s hs t ht => (guest s hs).trans (guest t ht).symm)

theorem ordinary_capped (T : List (Candidate y i x)) (nd : (T.map Candidate.key).Nodup)
    {j : Fin g} {z : Fin v} (hj : j≠i) (hz : z≠x) :
    (Candidate.affected (.inr (j,z)) T).length≤1 := by
  have unique := List.Pairwise.of_map Candidate.key
    (fun _ _ h q => h (congrArg Candidate.key q)) nd
  have sameKey (t : Candidate y i x) (h : t∈Candidate.affected (.inr (j,z)) T) :
      t.key=(j,z) := by
    rcases slot_dep (TestTerm.inspects_iff.mp (List.mem_filter.mp h).2) with b|b|b
    · exact Prod.ext b.1.symm b.2.symm
    · exact False.elim (hj b.1)
    · exact False.elim (hz b.2)
  have r := injective_image_le (Candidate.affected (.inr (j,z)) T)
    [((j,z):Fin g×Fin v)] Candidate.key (unique.filter _)
    (fun hs ht e => eq_of_nodup_key T Candidate.key nd
      (List.mem_filter.mp hs).1 (List.mem_filter.mp ht).1 e)
    (fun s hs => by simp [sameKey s hs])
  simpa using r

theorem sensitivity_of_count (T : List (Candidate y i x)) (a : Address v g) (B : Nat)
    {W : Rat} (hW : 0≤W) (bounds : ∀ t∈T, t.weight≤W)
    (count : (Candidate.affected a T).length≤B) :
    sensitivity (T.map Candidate.test) a≤(B:Rat)*W := by
  apply sensitivity_cardinal _ _ hW
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact bounds q hq
  · simpa only [Candidate.affected,List.filter_map,List.length_map,Function.comp_def] using count

end BHPT.TerminalMoments
