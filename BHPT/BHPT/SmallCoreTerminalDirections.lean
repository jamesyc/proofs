module
public import BHPT.SmallCoreTerminalFirstRows

@[expose] public section

/-! Use the original first-low choice for the complete directed roster.
Every native pair appears exactly once; row bills neither duplicate a
pair nor lose it when splitting into first and second demands. -/
namespace BHPT.SmallCore.SafePairs.Native
open BipartiteCopies ComplementaryFlow

variable {l : Nat} (H : Graph l) {q : Fin H.edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1} (C : (nativeShares H q lo hi).Choice)

noncomputable def source (e : Edge l) : Fin l := by
  classical
  exact if m : e∈H.edges then
    if C.firstLow (originalIndex H e m) then e.low else e.high else e.low

noncomputable def dest (e : Edge l) : Fin l := by
  classical
  exact if m : e∈H.edges then
    if C.firstLow (originalIndex H e m) then e.high else e.low else e.high

theorem orientation (e : Edge l) :
    (source H C e=e.low ∧ dest H C e=e.high) ∨
    (source H C e=e.high ∧ dest H C e=e.low) := by
  simp only [source,dest]
  split
  · split <;> simp_all
  · exact Or.inl ⟨rfl,rfl⟩

theorem source_ne_dest (e : Edge l) : source H C e≠dest H C e := by
  rcases orientation H C e with h|h
  · rw [h.1,h.2]; exact e.low_ne_high
  · rw [h.1,h.2]; exact e.low_ne_high.symm

theorem ends {e f : Edge l} :
    source H C e=source H C f→dest H C e=dest H C f→e=f := by
  intro a b
  rcases orientation H C e with h|h <;> rcases orientation H C f with j|j
  · exact Subtype.ext (Prod.ext (h.1.symm.trans (a.trans j.1)) (h.2.symm.trans (b.trans j.2)))
  · rw [h.1,j.1] at a
    rw [h.2,j.2] at b
    have le := e.property
    have lf := f.property
    change (e.low).val<(e.high).val at le
    rw [a,b] at le
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt lf) le)
  · rw [h.1,j.1] at a
    rw [h.2,j.2] at b
    have le := e.property
    have lf := f.property
    change (e.low).val<(e.high).val at le
    rw [a,b] at le
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt lf) le)
  · exact Subtype.ext (Prod.ext (h.2.symm.trans (b.trans j.2)) (h.1.symm.trans (a.trans j.1)))

theorem never_reverse {e f : Edge l} :
    source H C e=dest H C f→dest H C e=source H C f→False := by
  intro a b
  have ep (e : Edge l) : Orientation.name (source H C e,dest H C e)=e.val := by
    have nat : e.low.val≤e.high.val := Nat.le_of_lt e.property
    have eq : Orientation.name (e.low,e.high)=e.val := by
      rw [Orientation.name,ite_eq_left nat]
      rfl
    rcases orientation H C e with h|h
    · rw [h.1,h.2,eq]
    · rw [h.1,h.2]
      exact (Orientation.name_swap (e.low,e.high)).trans eq
  have eq : e=f := Subtype.ext ((ep e).symm.trans (by
    rw [a,b]
    exact (Orientation.name_swap (source H C f,dest H C f)).trans (ep f)))
  exact source_ne_dest H C e (eq.symm ▸ a)

noncomputable def outgoingPairs (i : Fin l) : List (Edge l) :=
  bucket H.edges (source H C) i

noncomputable def incomingPairs (i : Fin l) : List (Edge l) :=
  bucket H.edges (dest H C) i

noncomputable def firstList (i : Fin l) := (outgoingPairs H C i).map (dest H C)

noncomputable def secondList (i : Fin l) := (incomingPairs H C i).map (source H C)

theorem mem_firstList {i j : Fin l} :
    j∈firstList H C i↔∃ e∈H.edges,source H C e=i ∧ dest H C e=j := by
  unfold firstList outgoingPairs bucket
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨e,⟨em,a⟩,b⟩
    exact ⟨e,em,a,b⟩
  · rintro ⟨e,em,a,b⟩
    exact ⟨e,⟨em,a⟩,b⟩

theorem mem_secondList {i j : Fin l} :
    j∈secondList H C i↔∃ e∈H.edges,source H C e=j ∧ dest H C e=i := by
  unfold secondList incomingPairs bucket
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨e,⟨em,b⟩,a⟩
    exact ⟨e,em,a,b⟩
  · rintro ⟨e,em,a,b⟩
    exact ⟨e,⟨em,b⟩,a⟩

theorem directions : Directions (firstList H C) (secondList H C) where
  fwd i := by
    unfold firstList outgoingPairs bucket
    apply List.pairwise_map.mpr
    apply (H.nodup.filter _).imp_of_mem
    intro e f em fm ne eq
    exact ne (ends H C
      ((of_decide_eq_true (List.mem_filter.mp em).2).trans
        (of_decide_eq_true (List.mem_filter.mp fm).2).symm) eq)
  back i := by
    unfold secondList incomingPairs bucket
    apply List.pairwise_map.mpr
    apply (H.nodup.filter _).imp_of_mem
    intro e f em fm ne eq
    exact ne (ends H C eq
      ((of_decide_eq_true (List.mem_filter.mp em).2).trans
        (of_decide_eq_true (List.mem_filter.mp fm).2).symm))
  opposite i j := (mem_firstList H C).trans (mem_secondList H C).symm
  noBoth i j am bm := by
    obtain ⟨e,_,a,b⟩ := (mem_firstList H C).mp am
    obtain ⟨f,_,c,d⟩ := (mem_secondList H C).mp bm
    exact never_reverse H C (a.trans d.symm) (b.trans c.symm)

theorem adjacent_covered {i j : Fin l} (adj : H.Adj i j) :
    j∈firstList H C i ∨ i∈firstList H C j := by
  obtain ⟨e,em,s|s⟩ := adj <;>
    rcases orientation H C e with h|h
  · exact .inl ((mem_firstList H C).mpr ⟨e,em,h.1.trans s.1.symm,h.2.trans s.2.symm⟩)
  · exact .inr ((mem_firstList H C).mpr ⟨e,em,h.1.trans s.2.symm,h.2.trans s.1.symm⟩)
  · exact .inr ((mem_firstList H C).mpr ⟨e,em,h.1.trans s.2.symm,h.2.trans s.1.symm⟩)
  · exact .inl ((mem_firstList H C).mpr ⟨e,em,h.1.trans s.1.symm,h.2.trans s.2.symm⟩)

noncomputable def pairValue (f : Edge l→Nat) (i j : Fin l) : Nat := by
  classical
  exact if m : ∃ e∈H.edges,source H C e=i ∧ dest H C e=j then f (Classical.choose m) else 0

theorem pair_value {f : Edge l→Nat} {e : Edge l} (em : e∈H.edges) :
    pairValue H C f (source H C e) (dest H C e)=f e := by
  unfold pairValue
  let m : ∃ f∈H.edges,source H C f=source H C e ∧ dest H C f=dest H C e := ⟨e,em,rfl,rfl⟩
  rw [dite_eq_left m]
  have h := Classical.choose_spec m
  rw [ends H C h.2.1 h.2.2]

theorem debit_source {e : Edge l} (em : e∈H.edges) (missing : Edge l→Nat) :
    debitInvoice H C missing e (source H C e)=missing e := by
  simp only [source,debitInvoice,dite_eq_left em,ite_true]

theorem debit_dest {e : Edge l} (em : e∈H.edges) (missing : Edge l→Nat) :
    debitInvoice H C missing e (dest H C e)=0 := by
  have ne := (source_ne_dest H C e).symm
  unfold source at ne
  rw [dite_eq_left em] at ne
  simp only [debitInvoice,dite_eq_left em,ite_eq_right ne]

noncomputable def firstBill (b : Nat) (w : PairShares l) (missing : Edge l→Nat) :=
  pairValue H C (fun e => b*w e (source H C e)-missing e)

noncomputable def secondShare (w : PairShares l) :=
  pairValue H C (fun e => w e (dest H C e))

theorem bill_row_split (b : Nat) (w : PairShares l) (missing : Edge l→Nat)
    (off : ∀ e i,¬endpoint e i→w e i=0) (i : Fin l) :
    mass (firstList H C i) (firstBill H C b w missing i)+
      b*mass (secondList H C i) (fun j => secondShare H C w j i)=
    rowBill H b w (debitInvoice H C missing) i := by
  have point (e : Edge l) (em : e∈H.edges) :
      pairBill b w (debitInvoice H C missing) e i=
      ((if source H C e=i then b*w e (source H C e)-missing e else 0)+
       b*(if dest H C e=i then w e (dest H C e) else 0)) := by
    by_cases a : source H C e=i
    · have ne : dest H C e≠i := a ▸ (source_ne_dest H C e).symm
      rw [ite_eq_left a,ite_eq_right ne,←a]
      simp [pairBill,debit_source H C em]
    · by_cases z : dest H C e=i
      · rw [ite_eq_right a,ite_eq_left z,←z]
        simp [pairBill,debit_dest H C em]
      · have no : ¬endpoint e i := by
          intro ep
          rcases orientation H C e with o|o <;> rcases ep with h|h
          · exact a (o.1.trans h.symm)
          · exact z (o.2.trans h.symm)
          · exact z (o.2.trans h.symm)
          · exact a (o.1.trans h.symm)
        simp [pairBill,off e i no,a,z]
  have out :
      mass (firstList H C i) (firstBill H C b w missing i)=
      mass (outgoingPairs H C i) (fun e => b*w e (source H C e)-missing e) := by
    unfold firstList mass
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e em
    have h := List.mem_filter.mp em
    have eq : source H C e=i := of_decide_eq_true h.2
    exact eq ▸ pair_value H C (f:=fun f => b*w f (source H C f)-missing f) h.1
  have inc :
      mass (secondList H C i) (fun j => secondShare H C w j i)=
      mass (incomingPairs H C i) (fun e => w e (dest H C e)) := by
    unfold secondList mass
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e em
    have h := List.mem_filter.mp em
    have eq : dest H C e=i := of_decide_eq_true h.2
    exact eq ▸ pair_value H C (f:=fun f => w f (dest H C f)) h.1
  rw [out,inc]
  unfold outgoingPairs incomingPairs rowBill
  have aux (T : List (Edge l)) (inside : T⊆H.edges) :
      mass (bucket T (source H C) i) (fun e => b*w e (source H C e)-missing e)+
      b*mass (bucket T (dest H C) i) (fun e => w e (dest H C e))=
      mass T (fun e => pairBill b w (debitInvoice H C missing) e i) := by
    induction T with
    | nil => simp [bucket,mass]
    | cons e es ih =>
      have em := inside (List.mem_cons_self : e∈e::es)
      have q := ih (fun _ z => inside (List.mem_cons_of_mem _ z))
      have h := point e em
      unfold bucket at q
      simp only [bucket,List.filter_cons,decide_eq_true_eq]
      by_cases a : source H C e=i <;> by_cases z : dest H C e=i <;>
        simp only [a,z,ite_true,ite_false,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at h ⊢ <;>
        simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at q ⊢ <;> simp only [a,z,h,Nat.zero_add] <;> omega
  exact aux H.edges (fun _ h => h)

end BHPT.SmallCore.SafePairs.Native
