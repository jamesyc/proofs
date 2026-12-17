module
public import BHPT.ProductDrift
public import BHPT.InfluenceCauchy

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def acceptedAt (S : State G) (x : Fin v) (ω : Address v m→Bool) : List (Fin m) :=
  (selected S (fun e => ω (.inl e))).filter fun e => decide (x∈G.support e)

theorem at_most_one_accepted (S : State G) (x : Fin v) (ω : Address v m→Bool) :
    (acceptedAt S x ω).length≤1 := by
  let L := acceptedAt S x ω
  cases h : L with
  | nil =>
    change L.length≤1
    rw [h]
    exact Nat.zero_le _
  | cons a A =>
    cases A with
    | nil =>
      change L.length≤1
      rw [h]
      exact Nat.le_refl _
    | cons b B =>
      have hA : a∈L := by rw [h]; simp
      have hB : b∈L := by rw [h]; simp
      have nd : L.Nodup := ((List.nodup_finRange m).filter _).filter _
      rw [h] at nd
      have neq : a≠b := fun ab => (List.nodup_cons.mp nd).1 (ab.symm ▸ (List.mem_cons_self ..))
      have aa := List.mem_filter.mp hA
      have bb := List.mem_filter.mp hB
      exact False.elim (selected_away aa.1 bb.1 neq x (of_decide_eq_true aa.2) (of_decide_eq_true bb.2))

theorem jump_selected (S : State G) (x : Fin v) (f : Fin m→Rat) (base : Rat) (ω : Address v m→Bool) :
    jumpSum S x f base ω = ((acceptedAt S x ω).map (fun e => f e-base)).sum := by
  unfold jumpSum acceptedAt selected
  rw [List.filter_filter,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases h : x∈G.support e <;> cases isolated S (fun b => ω (.inl b)) e <;> simp [h,indicator]

theorem potential_choice (S : State G) (x : Fin v) (f : Fin m→Rat) (base ref : Rat) (ω : Address v m→Bool) :
    potential S x f base ref ω=ref ∨ potential S x f base ref ω=base ∨ ∃ e,potential S x f base ref ω=f e := by
  unfold potential
  by_cases h : liveAfter S x ω=true
  · exact .inl (ite_eq_left h)
  · rw [ite_eq_right h,jump_selected]
    have ha := at_most_one_accepted S x ω
    cases al : acceptedAt S x ω with
    | nil =>
      exact .inr (.inl (Rat.add_zero _))
    | cons e E =>
      have len : E.length=0 := by rw [al,List.length_cons] at ha; omega
      have nil := List.length_eq_zero_iff.mp len
      subst E
      refine .inr (.inr ⟨e,?_⟩)
      change base+(f e-base+0)=f e
      grind

structure Factor (v m : Nat) where
  site : Fin v
  base : Rat
  ref : Rat
  value : Fin m→Rat

abbrev ProductTest (v m : Nat) := List (List (Factor v m))

def Factor.read (S : State G) (f : Factor v m) (ω : Address v m→Bool) : Rat :=
  potential S f.site f.value f.base f.ref ω

def Factor.Boxed (f : Factor v m) (C : Rat) : Prop :=
  Box f.base C ∧ Box f.ref C ∧ ∀ e, Box (f.value e) C

def termScore (S : State G) (t : List (Factor v m)) (ω : Address v m→Bool) : Rat :=
  (t.map fun f => f.read S ω).prod

def testScore (S : State G) (T : ProductTest v m) (ω : Address v m→Bool) : Rat :=
  (T.map fun t => termScore S t ω).sum

theorem Factor.read_box (S : State G) (f : Factor v m) {C : Rat}
    (h : f.Boxed C) (ω : Address v m→Bool) : Box (f.read S ω) C := by
  rcases potential_choice S f.site f.value f.base f.ref ω with r|b|e
  · simpa only [Factor.read,r] using h.2.1
  · simpa only [Factor.read,b] using h.1
  · obtain ⟨e,eq⟩ := e
    simpa only [Factor.read,eq] using h.2.2 e

theorem term_score_box (S : State G) (T : List (Factor v m)) {C : Rat}
    (h : ∀ f∈T, f.Boxed C) (ω : Address v m→Bool) : Box (termScore S T ω) (C^T.length) := by
  induction T with
  | nil =>
    change Box 1 (C^0)
    rw [Rat.pow_zero]
    exact ⟨by decide,Rat.le_refl⟩
  | cons f T ih =>
    have q := (f.read_box S (h f (List.mem_cons_self ..)) ω).mul (ih (fun x hx => h x (List.mem_cons_of_mem f hx)))
    change Box (f.read S ω * termScore S T ω) (C^(T.length+1))
    rw [Rat.pow_succ,Rat.mul_comm (C^T.length)]
    exact q

end BHPT.Nibble
