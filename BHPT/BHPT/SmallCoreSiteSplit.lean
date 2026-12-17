module
public import BHPT.SmallCoreSiteInventory

@[expose] public section

/-! A sampling prefix is selected from the actual parent-first task
order. Every original occurrence is then assigned once to a pool;
the mean discrepancy is independent of the number of sites. -/
namespace BHPT.SmallCore.SiteInventory
open SafePairs DiffuseOwner

theorem first_weight_crossing (L : List α) (w : α→Rat) (q M : Rat)
    (q0 : 0<q) (enough : q≤rowMass L w) (weights : ∀ x∈L,0≤w x ∧ w x≤M) :
    ∃ P x R,L=P++x::R ∧ rowMass P w<q ∧
      q≤rowMass (P++[x]) w ∧ rowMass (P++[x]) w<q+M := by
  induction L generalizing q with
  | nil =>
    change q≤0 at enough
    exact False.elim (Rat.not_le.mpr q0 enough)
  | cons x L ih =>
    have a := weights x List.mem_cons_self
    by_cases hit : q≤w x
    · refine ⟨[],x,L,rfl,q0,?_,?_⟩
      · simpa [rowMass,Rat.add_zero] using hit
      · change w x+0<q+M
        rw [Rat.add_zero]
        grind
    · have q'0 : 0<q-w x := by
        have c := Rat.not_le.mp hit
        grind
      have qe : q-w x≤rowMass L w := by
        change q≤w x+rowMass L w at enough
        grind
      obtain ⟨P,y,R,exact,prior,reached,over⟩ := ih (q-w x) q'0 qe
        (fun y ym => weights y (List.mem_cons_of_mem _ ym))
      refine ⟨x::P,y,R,?_,?_,?_,?_⟩
      · exact congrArg (List.cons x) exact
      · change w x+rowMass P w<q
        grind
      · change q≤w x+rowMass (P++[y]) w
        grind
      · change w x+rowMass (P++[y]) w<q+M
        grind

/-- Bad sites stay in their original positions within the prefix. Only
the good sites carry sample weight; this is not a sorted weight list. -/
theorem sample_prefix (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (degreeScale C target M : Rat) (pos : 0<target) (M0 : 0≤M)
    (enough : target≤rowMass ((order T root fixed).filter (good T root fixed degreeScale C))
      (fun x => (tipCount T x:Rat)))
    (maxSite : ∀ x∈order T root fixed,(tipCount T x:Rat)≤M) :
    ∃ P R, order T root fixed=P++R ∧
      target≤rowMass (P.filter (good T root fixed degreeScale C)) (fun x => (tipCount T x:Rat)) ∧
      rowMass (P.filter (good T root fixed degreeScale C)) (fun x => (tipCount T x:Rat))<target+M ∧
      (∀ z : List (Fin T.order), z.IsPrefix P→z.length<P.length→
        rowMass (z.filter (good T root fixed degreeScale C)) (fun x => (tipCount T x:Rat))<target) := by
  let U := order T root fixed
  let keep := good T root fixed degreeScale C
  let w (x : Fin T.order) : Rat := (tipCount T x:Rat)
  let a (x : Fin T.order) : Rat := if keep x then w x else 0
  have room : target≤rowMass U a := by
    simpa only [rowMass_filter] using enough
  have step (x : Fin T.order) (xm : x∈U) : 0≤a x ∧ a x≤M := by
    unfold a
    split
    · exact ⟨Rat.natCast_nonneg,maxSite x xm⟩
    · exact ⟨Rat.le_refl,M0⟩
  obtain ⟨P,x,R,same,prior,reached,over⟩ := first_weight_crossing U a target M pos room step
  have split : U=(P++[x])++R := by simpa only [List.append_assoc,List.singleton_append] using same
  refine ⟨P++[x],R,split,?_,?_,?_⟩
  · simpa only [rowMass_filter] using reached
  · simpa only [rowMass_filter] using over
  · intro z initial short
    have first : z.IsPrefix P := by
      have eq := List.prefix_iff_eq_take.mp initial
      have b : z.length≤P.length := by simp only [List.length_append,List.length_singleton] at short; omega
      rw [List.take_append_of_le_length b] at eq
      rw [eq]
      exact List.take_prefix _ _
    obtain ⟨s,rest⟩ := first
    have le : rowMass z a≤rowMass P a := by
      rw [←rest]
      simp only [rowMass,List.map_append,List.sum_append]
      have nonneg : 0≤rowMass s a := by
        have h := rowMass_le s (fun _ => 0) a (fun u hu => by
          apply (step u ?_).1
          rw [same,←rest]
          exact List.mem_append_left _ (List.mem_append_right z hu))
        rwa [rowMass_const,Rat.zero_mul] at h
      change rowMass z a≤rowMass z a+rowMass s a
      grind
    rw [rowMass_filter]
    change rowMass z a<target
    grind

/-- Least-weight assignment for one fixed guest and type, with exact
conservation and discrepancy relative to the common pool mean. -/
theorem balanced_pool_counts {p : Nat} (L : List α) (w : α→Nat) (M : Nat)
    (small : ∀ x∈L,w x≤M) :
    ∃ a : Fin L.length→Fin (p+1),∀ j,
      mass L w≤(p+1)*(binLoad (fun i => w (L.get i)) a j+M) ∧
      (p+1)*binLoad (fun i => w (L.get i)) a j≤mass L w+(p+1)*M := by
  let f (i : Fin L.length) := w (L.get i)
  let pA : Fin L.length→Fin (p+1) := allocate f
  have win (i : Fin L.length) : f i≤M := small _ (List.get_mem _ i)
  have exactMass : Series f=mass L w := by
    unfold Series mass
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    · intro i il ir
      simp [f]
  refine ⟨pA,?_⟩
  intro j
  have b₁ := series_le (binLoad f pA) (fun _ => binLoad f pA j+M) (fun i =>
    allocate_span f win i j)
  rw [sum_binLoad,series_const,exactMass] at b₁
  have b₂ := series_le (fun _ : Fin (p+1) => binLoad f pA j) (fun i => binLoad f pA i+M)
    (fun i => allocate_span f win j i)
  rw [series_const,series_add,sum_binLoad,series_const,exactMass] at b₂
  exact ⟨b₁,b₂⟩

end BHPT.SmallCore.SiteInventory
