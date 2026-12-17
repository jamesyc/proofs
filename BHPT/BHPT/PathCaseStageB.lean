module
public import BHPT.PathCaseParitySweep
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! Combine the actual first odd-head placement and the exact paired
sweep. The certificate carries the original guest slot and edge lists,
the physical graph complement, the small deletion degree, and the
retained pending-path parity. -/

namespace BHPT.PathCase.LeafRoster

open BHPT.SmallCore
variable {v g : Nat} {L : LeafRoster v g} {H : Graph v} {orient : Edge v → Bool}

private theorem oriented_adj {e : Edge v} (m : e ∈ H.edges) :
    H.Adj (orientedTail orient e) (orientedHead orient e) := by
  refine ⟨e,m,?_⟩
  cases d : orient e <;> simp [orientedTail,orientedHead,d]

noncomputable def firstBill (S : L.TargetSelection H orient) (x : Fin v) : L.Bill H where
  leaf := chooseLeaf S x
  head := x
  allowed := (choice_legal S x).1
  adj := by
    have law := chooseEdge_legal S x
    have j := oriented_adj (orient := orient) law.1
    rwa [law.2.1,law.2.2] at j

@[simp] theorem firstBill_edge (S : L.TargetSelection H orient) (x : Fin v) :
    (firstBill S x).edge = chooseEdge S x := by
  let e := chooseEdge S x
  have E := chooseEdge_legal S x
  change Edge.ofDistinct (L.parent (chooseLeaf S x)) x (Graph.adj_ne (firstBill S x).adj) = e
  have d : orientedTail orient e ≠ orientedHead orient e :=
    Graph.adj_ne (oriented_adj (orient := orient) E.1)
  have f (u w : Fin v) (h : u ≠ w) (t : u = L.parent (chooseLeaf S x)) (k : w = x) :
      Edge.ofDistinct u w h = Edge.ofDistinct (L.parent (chooseLeaf S x)) x
        (Graph.adj_ne (firstBill S x).adj) := by subst u; subst w; rfl
  rw [←f _ _ d E.2.1 E.2.2]
  cases h : orient e
  · simpa only [orientedTail,orientedHead,h,Bool.false_eq_true,ite_false] using Edge.canonical_high_low e
  · simpa only [orientedTail,orientedHead,h,ite_true] using Edge.canonical_low_high e

noncomputable def firstBills (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    List (L.Bill H) := (L.oddTargets H P).map (firstBill S)

@[simp] theorem firstBills_ids (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (firstBills S P).map Bill.leaf = firstLeaves S P := by
  simp only [firstBills,List.map_map,firstLeaves,Function.comp_def,firstBill]

@[simp] theorem firstBills_edges (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (firstBills S P).map Bill.edge = firstEdges S P := by
  simp [firstBills,firstEdges,List.map_map,Function.comp_def]

@[simp] theorem firstBills_heads (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (firstBills S P).map Bill.head = L.oddTargets H P := by
  simp only [firstBills,List.map_map,Function.comp_def,firstBill]
  exact List.map_id _

theorem firstBills_paid (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    L.Paid H (firstBills S P) := by
  refine ⟨by rw [firstBills_ids]; exact firstLeaves_nodup S P,
    by rw [firstBills_edges]; exact firstEdges_nodup S P,?_⟩
  rw [firstBills,List.map_map]
  exact List.pairwise_map.mpr ((L.oddTargets_nodup H P).imp (fun a e => a (congrArg Prod.snd e)))

private theorem count_point (W : List (Fin v)) (n : W.Nodup) (x : Fin v) :
    W.countP (fun y => y == x) = if x ∈ W then 1 else 0 := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have an := List.nodup_cons.mp n
    have h := ih an.2
    by_cases e : a = x
    · subst a
      simp [an.1,h]
    · simp [e,Ne.symm e,h]

theorem firstBills_headCount (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) (x : Fin v) :
    L.headCount H (firstBills S P) x =
      (H.degree x + endIncidence x P + L.parentCount x) % 2 := by
  change (firstBills S P).countP ((fun y => y == x) ∘ Bill.head) = _
  rw [←List.countP_map,firstBills_heads,count_point _ (L.oddTargets_nodup H P)]
  have eq : x ∈ L.oddTargets H P ↔
      (H.degree x + endIncidence x P + L.parentCount x) % 2 = 1 := by
    simp [oddTargets,needsOdd]
  by_cases h : x ∈ L.oddTargets H P
  · rw [ite_eq_left h,(eq.mp h)]
  · rw [ite_eq_right h]
    have p : (H.degree x + endIncidence x P + L.parentCount x) % 2 ≠ 1 := fun z => h (eq.mpr z)
    omega

private theorem flat_pairs {α β : Type} (W : List α) (f g : α → β) :
    (W.flatMap fun x => [f x,g x]).Perm (W.map f ++ W.map g) := by
  induction W with
  | nil => exact .refl _
  | cons a W ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons]
    apply List.Perm.cons
    exact (ih.cons _).trans List.perm_middle.symm

def LeafPairs.jobs {W : List (Fin L.count)} (A : L.LeafPairs W) :
    List (Fin L.count × Fin L.count) := A.left.attach.map fun x => (x.val,A.matching.pick x)

theorem LeafPairs.jobs_apart {W : List (Fin L.count)} (A : L.LeafPairs W)
    (p : Fin L.count × Fin L.count) (h : p ∈ A.jobs) : L.apart p.1 p.2 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact (A.matching.legal x).2

theorem LeafPairs.jobs_stock {W : List (Fin L.count)} (A : L.LeafPairs W) :
    (L.pairLeaves A.jobs).Perm W := by
  unfold LeafPairs.jobs pairLeaves
  rw [List.flatMap_map]
  have e := flat_pairs A.left.attach Subtype.val A.matching.pick
  rw [List.attach_map_subtype_val] at e
  exact (e.trans (A.exactRight.append_left _)).trans (List.Perm.of_eq A.partition)

private theorem count_cond_union (W : List α) (p q : α → Bool) :
    W.countP (fun x => p x || q x) ≤ W.countP p + W.countP q := by
  induction W with
  | nil => simp
  | cons a W ih =>
    cases h : p a <;> cases k : q a <;> simp [h,k] <;> omega

private theorem subcount {W V : List (Fin L.count)} (nd : W.Nodup) (s : W ⊆ V)
    (p : Fin L.count → Bool) : W.countP p ≤ V.countP p := by
  simp only [List.countP_eq_length_filter]
  have q : (W.filter p).Nodup := nd.filter _
  apply q.length_le_of_subset
  intro x hx
  exact List.mem_filter.mpr ⟨s (List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩

private theorem conflict_bound {W : List (Fin L.count)} (nd : W.Nodup) {a : Fin L.count} :
    (W.filter fun y => !decide (L.apart a y)).length ≤ L.parentCount (L.parent a)+L.guestCount (L.guest a) := by
  let p := fun y => L.parent y == L.parent a
  let q := fun y => L.guest y == L.guest a
  have e : (fun y => !decide (L.apart a y)) = (fun y => p y || q y) := by
    funext y
    have bb : (L.parent a = L.parent y) ↔ L.parent y = L.parent a := eq_comm
    have cc : (L.guest a = L.guest y) ↔ L.guest y = L.guest a := eq_comm
    by_cases b : L.parent y = L.parent a <;> by_cases c : L.guest y = L.guest a <;>
      simp [p,q,apart,bb,cc,b,c]
  rw [e,←List.countP_eq_length_filter]
  refine Nat.le_trans (count_cond_union W p q) (Nat.add_le_add ?_ ?_)
  · exact subcount nd (fun _ _ => List.mem_finRange _) p
  · exact subcount nd (fun _ _ => List.mem_finRange _) q

private theorem sum_point_count (f : α → Fin v) (W : List α) (x : Fin v) :
    (W.map fun b => point x (f b)).sum = (W.countP fun b => f b == x) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    have m : (x = f a) ↔ (f a = x) := eq_comm
    by_cases e : f a = x <;> simp [point,m,e,Nat.add_comm]

structure BReceipt (P : List (Fin v × Fin v)) (PC q : Nat) where
  bills : List (L.Bill H)
  paid : L.Paid H bills
  allLeaves : (bills.map Bill.leaf).Perm (List.finRange L.count)
  residual : Graph v
  exact : H.edges.Perm (residual.edges ++ bills.map Bill.edge)
  degree : ∀ x, edgeIncidence x (bills.map Bill.edge) ≤ PC+q+1
  parity : LedgerParity residual P
  length : residual.edges.length + L.count = H.edges.length

/-- The full exact parity stage from genuine raw incidence tests.
The first Hall selection must be legal in the actual A residual; the
pair candidate tests are on the same graph. Physical and slot
exclusivity are consequences of the algorithm. -/
theorem pay_real_parity (S : L.TargetSelection H orient) (P : List (Fin v × Fin v))
    (GC PC q z : Nat) (mass : L.count < (z+1)*q) (leftLarge : v+4*(PC+GC) ≤ L.count)
    (smallG : ∀ i, L.guestCount i ≤ GC) (smallP : ∀ x, L.parentCount x ≤ PC)
    (enough : ∀ a b, L.apart a b →
      2*GC+2*(PC+q+1)+z < (L.jointCandidates H a b).length) :
    Nonempty (BReceipt (L := L) (H := H) P PC q) := by
  let B := firstBills S P
  let R := unassigned S P
  have nR : R.Nodup := Hall.without_nodup (List.nodup_finRange _)
  have rev : (R ++ B.map Bill.leaf).Perm (List.finRange L.count) := by
    rw [show B.map Bill.leaf = firstLeaves S P from firstBills_ids S P]
    exact List.perm_append_comm.trans
      (Hall.perm_without (List.nodup_finRange _) (firstLeaves_nodup S P)
        (fun _ _ => List.mem_finRange _))
  have len := rev.length_eq
  rw [List.length_append,List.length_finRange] at len
  have Bcap : (B.map Bill.leaf).length ≤ v := by
    have hb : (L.oddTargets H P).length ≤ v := by
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)
    simpa [B,firstBills,firstLeaves] using hb
  obtain ⟨J⟩ := L.pair_even R nR (unassigned_even S P) (PC+GC) (by omega)
    (fun a _ => Nat.le_trans (conflict_bound nR) (Nat.add_le_add (smallP _) (smallG _)))
  have perm := (J.jobs_stock.append_right (B.map Bill.leaf)).trans rev
  have ini x : L.headCount H B x ≤ q+1 := by
    rw [firstBills_headCount]
    omega
  obtain ⟨u⟩ := L.pay_pairs H B J.jobs (firstBills_paid S P)
    (perm.nodup_iff.mpr (List.nodup_finRange _)) GC PC q z mass smallG smallP ini
    J.jobs_apart (fun p hx => enough _ _ (J.jobs_apart p hx))
  have uIds := u.leafStock.trans perm
  let G := GraphRemainder H (u.after.map Bill.edge)
  have esub : u.after.map Bill.edge ⊆ H.edges := by
    intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    exact b.edge_mem
  have ex : H.edges.Perm (G.edges ++ u.after.map Bill.edge) :=
    (Hall.perm_without H.nodup u.paid.edges esub).symm.trans List.perm_append_comm
  have pc (x : Fin v) : parentIncidence x (u.after.map Bill.leafEdge) = L.parentCount x := by
    have eq := uIds.countP_eq (p := fun a => L.parent a == x)
    rw [List.countP_map] at eq
    unfold parentIncidence
    rw [List.map_map]
    exact (sum_point_count (fun b : L.Bill H => L.parent b.leaf) u.after x).trans eq
  have hc (x : Fin v) : tipIncidence x (u.after.map Bill.leafEdge) = L.headCount H u.after x := by
    unfold tipIncidence
    rw [List.map_map]
    exact sum_point_count Bill.head u.after x
  have length := ex.length_eq
  have ll : u.after.length = L.count := by
    simpa only [List.length_map,List.length_finRange] using uIds.length_eq
  refine ⟨⟨u.after,u.paid,uIds,G,ex,?_,?_,?_⟩⟩
  · intro x
    have h : u.after.map Bill.edge = (u.after.map Bill.leafEdge).map RealLeafEdge.image := by
      simp [List.map_map,Function.comp_def,Bill.edge]
    rw [h,leaf_image_incidence,pc,hc]
    simpa only [Nat.add_assoc] using Nat.add_le_add (smallP x) (u.cap x)
  · have ex' : H.edges.Perm (G.edges ++ (u.after.map Bill.leafEdge).map RealLeafEdge.image) := by
      rw [List.map_map]
      exact ex
    apply (real_leaf_payment_iff P (u.after.map Bill.leafEdge) ex').mpr
    intro x
    rw [hc,pc,u.parity,firstBills_headCount]
    change _ = (H.degree x + _ + _) % 2
    omega
  · simpa only [List.length_append,List.length_map,ll] using length.symm

end BHPT.PathCase.LeafRoster
