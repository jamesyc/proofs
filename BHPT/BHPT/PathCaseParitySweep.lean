module
public import BHPT.PathCaseParityPairs
public import BHPT.PathCaseRouting

@[expose] public section

/-! The actual second Stage-B sweep: a paired read shares a head, but
uses two distinct physical edges and two distinct guest slots. The
charged exclusions are computed from the live list, not postulated as
a reserve surviving greedy choices. -/

namespace BHPT.PathCase.LeafRoster

open BHPT.SmallCore

variable {v g : Nat} (L : LeafRoster v g) (H : Graph v)

private theorem ends {x y : Fin v} (h : x ≠ y) :
    ((Edge.ofDistinct x y h).low = x ∧ (Edge.ofDistinct x y h).high = y) ∨
    ((Edge.ofDistinct x y h).low = y ∧ (Edge.ofDistinct x y h).high = x) := by
  unfold Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem ends_eq {x y z t : Fin v} (xy : x ≠ y) (zt : z ≠ t)
    (e : Edge.ofDistinct x y xy = Edge.ofDistinct z t zt) :
    (x = z ∧ y = t) ∨ (x = t ∧ y = z) := by
  have h := ends xy
  rw [e] at h
  rcases h with h | h <;> rcases ends zt with k | k
  · exact .inl ⟨h.1.symm.trans k.1,h.2.symm.trans k.2⟩
  · exact .inr ⟨h.1.symm.trans k.1,h.2.symm.trans k.2⟩
  · exact .inr ⟨h.2.symm.trans k.2,h.1.symm.trans k.1⟩
  · exact .inl ⟨h.2.symm.trans k.2,h.1.symm.trans k.1⟩

structure Bill where
  leaf : Fin L.count
  head : Fin v
  allowed : L.allowed (L.guest leaf) head = true
  adj : H.Adj (L.parent leaf) head

namespace Bill

variable {L H}

def leafEdge (b : L.Bill H) : RealLeafEdge v := ⟨_, b.head, Graph.adj_ne b.adj⟩

def edge (b : L.Bill H) : Edge v := b.leafEdge.image

def slot (b : L.Bill H) : Fin g × Fin v := (L.guest b.leaf,b.head)

theorem edge_mem (b : L.Bill H) : b.edge ∈ H.edges := H.mem_edge_of_adj (Graph.adj_ne b.adj) b.adj

end Bill

structure Paid (B : List (L.Bill H)) : Prop where
  leaves : (B.map Bill.leaf).Nodup
  edges : (B.map Bill.edge).Nodup
  slots : (B.map Bill.slot).Nodup

def pairLeaves (J : List (Fin L.count × Fin L.count)) : List (Fin L.count) :=
  J.flatMap fun p => [p.1,p.2]

def headCount (B : List (L.Bill H)) (x : Fin v) : Nat :=
  B.countP fun b => b.head == x

def parentCountPaid (B : List (L.Bill H)) (x : Fin v) : Nat :=
  B.countP fun b => L.parent b.leaf == x

def guestCount (i : Fin g) : Nat :=
  (List.finRange L.count).countP fun a => L.guest a == i

private theorem countPaid_le {B : List (L.Bill H)} (n : (B.map Bill.leaf).Nodup)
    (p : Fin L.count → Bool) : (B.countP fun b => p b.leaf) ≤ (List.finRange L.count).countP p := by
  change B.countP (p ∘ Bill.leaf) ≤ _
  rw [← List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
  have nd : ((B.map Bill.leaf).filter p).Nodup := n.filter _
  apply nd.length_le_of_subset
  intro a ma
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp ma).2⟩

/-- The live list of hosts already used by one guest. -/
def blockedGuest (B : List (L.Bill H)) (i : Fin g) : List (Fin v) :=
  (B.filter fun b => L.guest b.leaf == i).map Bill.head

theorem blockedGuest_length {B : List (L.Bill H)} (n : (B.map Bill.leaf).Nodup) (i : Fin g) :
    (L.blockedGuest H B i).length ≤ L.guestCount i := by
  simp only [blockedGuest,List.length_map,←List.countP_eq_length_filter]
  exact L.countPaid_le H n (fun a => L.guest a == i)

def opposite (x : Fin v) (b : L.Bill H) : Option (Fin v) :=
  if x = L.parent b.leaf then some b.head else if x = b.head then some (L.parent b.leaf) else none

/-- The live list of physical partners already paid at a fixed host. -/
def blockedParent (B : List (L.Bill H)) (x : Fin v) : List (Fin v) :=
  B.filterMap (L.opposite H x)

theorem blockedParent_length (B : List (L.Bill H)) (x : Fin v) :
    (L.blockedParent H B x).length ≤ L.parentCountPaid H B x + L.headCount H B x := by
  induction B with
  | nil => simp [blockedParent,parentCountPaid,headCount]
  | cons a B ih =>
    have rp : (x = L.parent a.leaf) ↔ L.parent a.leaf = x := eq_comm
    have rh : (x = a.head) ↔ a.head = x := eq_comm
    by_cases p : L.parent a.leaf = x <;> by_cases h : a.head = x <;>
      simp [blockedParent,parentCountPaid,headCount,opposite,rp,rh,p,h] at ih ⊢ <;> omega

theorem blockedParent_of_edge {B : List (L.Bill H)} (b : L.Bill H)
    (m : b.edge ∈ B.map Bill.edge) : b.head ∈ L.blockedParent H B (L.parent b.leaf) := by
  obtain ⟨c,hc,e⟩ := List.mem_map.mp m
  have he : Edge.ofDistinct (L.parent b.leaf) b.head (Graph.adj_ne b.adj) =
      Edge.ofDistinct (L.parent c.leaf) c.head (Graph.adj_ne c.adj) := e.symm
  apply List.mem_filterMap.mpr
  refine ⟨c,hc,?_⟩
  rcases ends_eq _ _ he with a | a
  · simp [opposite,a.1,a.2]
  · simp [opposite,a.1,a.2]

theorem blockedGuest_of_slot {B : List (L.Bill H)} (b : L.Bill H)
    (m : b.slot ∈ B.map Bill.slot) : b.head ∈ L.blockedGuest H B (L.guest b.leaf) := by
  obtain ⟨c,hc,e⟩ := List.mem_map.mp m
  have i := congrArg Prod.fst e
  have j := congrArg Prod.snd e
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,by simpa [Bill.slot] using i⟩,j⟩

def saturated (B : List (L.Bill H)) (q : Nat) : List (Fin v) :=
  (List.finRange v).filter (fun x => decide (q ≤ L.headCount H B x))

private theorem multiplication_le_sum (f : α → Nat) (W : List α) (q : Nat)
    (ge : ∀ x ∈ W, q ≤ f x) : W.length*q ≤ (W.map f).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have a0 := ge a (by simp)
    have h := ih (fun x hx => ge x (by simp [hx]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
    omega

private theorem nat_perm_sum {W V : List Nat} (p : W.Perm V) : W.sum = V.sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]
  | swap a b W => simp [Nat.add_left_comm]
  | trans p q e f => exact e.trans f

theorem saturated_bound (B : List (L.Bill H)) (q z : Nat)
    (h : B.length < (z+1)*q) : (L.saturated H B q).length ≤ z := by
  let S := L.saturated H B q
  let V := List.finRange v
  have sd : S.Nodup := (List.nodup_finRange _).filter _
  have sub : S ⊆ V := fun x _ => List.mem_finRange x
  have e := (Hall.perm_without (List.nodup_finRange v) sd sub).map (L.headCount H B)
  have mass := nat_perm_sum e
  rw [List.map_append,List.sum_append] at mass
  have c := multiplication_le_sum (L.headCount H B) S q (fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2)
  have mm : (V.map (L.headCount H B)).sum = B.length := by
    have eq := series_count_fibres (Bill.head : L.Bill H → Fin v) B
    simpa only [Series,V,headCount,List.finRange,List.map_ofFn,Function.comp_def] using eq
  change _ = (V.map (L.headCount H B)).sum at mass
  rw [mm] at mass
  have le : S.length*q ≤ B.length := by omega
  change S.length ≤ z
  apply Nat.le_of_lt_succ
  apply Classical.byContradiction
  intro hn
  have h' : (z+1)*q ≤ S.length*q := Nat.mul_le_mul_right q (Nat.le_of_not_gt hn)
  exact (Nat.not_lt_of_ge h') (Nat.lt_of_le_of_lt le h)

noncomputable def jointCandidates (a b : Fin L.count) : List (Fin v) := by
  classical
  exact commonCandidates H
    ((List.finRange v).filter fun h => L.allowed (L.guest a) h && L.allowed (L.guest b) h)
    (L.parent a) (L.parent b)

theorem jointCandidates_nodup (a b : Fin L.count) : (L.jointCandidates H a b).Nodup :=
  commonCandidates_nodup H _ _ _

/-- The receipt extends the *actual* irreversible paid list; no
ghost placements or reused guest positions can enter the ledger. -/
structure PairPaid (B : List (L.Bill H)) (J : List (Fin L.count × Fin L.count)) (q : Nat) where
  after : List (L.Bill H)
  paid : L.Paid H after
  leafStock : (after.map Bill.leaf).Perm (L.pairLeaves J ++ B.map Bill.leaf)
  old : B ⊆ after
  cap : ∀ x, L.headCount H after x ≤ q+1
  parity : ∀ x, L.headCount H after x % 2 = L.headCount H B x % 2

private theorem new_bills {B : List (L.Bill H)} (P : L.Paid H B)
    (a b : L.Bill H) (same : a.head = b.head)
    (p : L.apart a.leaf b.leaf) (ab : a.leaf ∉ B.map Bill.leaf) (bb : b.leaf ∉ B.map Bill.leaf)
    (ga : a.head ∉ L.blockedGuest H B (L.guest a.leaf))
    (gb : b.head ∉ L.blockedGuest H B (L.guest b.leaf))
    (ea : a.head ∉ L.blockedParent H B (L.parent a.leaf))
    (eb : b.head ∉ L.blockedParent H B (L.parent b.leaf)) : L.Paid H (b::a::B) := by
  have a_b : a.leaf ≠ b.leaf := fun h => p.1 (congrArg L.guest h)
  have sl : a.slot ≠ b.slot := fun h => p.1 (congrArg Prod.fst h)
  have ed : a.edge ≠ b.edge := by
    intro h
    have eq := ends_eq (Graph.adj_ne a.adj) (Graph.adj_ne b.adj) h
    rcases eq with q | q
    · exact p.2 q.1
    · exact (Graph.adj_ne a.adj) (q.1.trans same.symm)
  refine ⟨?_,?_,?_⟩
  · simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨a_b.symm,bb⟩,ab,P.leaves⟩
  · simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨ed.symm,fun q => eb (L.blockedParent_of_edge H b q)⟩,
      fun q => ea (L.blockedParent_of_edge H a q),P.edges⟩
  · simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨sl.symm,fun q => gb (L.blockedGuest_of_slot H b q)⟩,
      fun q => ga (L.blockedGuest_of_slot H a q),P.slots⟩


/-- Direct greedy payment using the actual original untrimmed selected
masks. Every step has at most two guest charges, two physical-partner
charges, and one saturation charge. The conserved ID roster bounds
the number of saturated heads. -/
theorem pay_pairs (B : List (L.Bill H)) (J : List (Fin L.count × Fin L.count))
    (P : L.Paid H B) (ids : (L.pairLeaves J ++ B.map Bill.leaf).Nodup)
    (GC PC q z : Nat) (mass : L.count < (z+1)*q)
    (smallG : ∀ i, L.guestCount i ≤ GC) (smallP : ∀ x, L.parentCount x ≤ PC)
    (initial : ∀ x, L.headCount H B x ≤ q+1)
    (apart : ∀ p ∈ J, L.apart p.1 p.2)
    (enough : ∀ p ∈ J, 2*GC+2*(PC+q+1)+z < (L.jointCandidates H p.1 p.2).length) :
    Nonempty (L.PairPaid H B J q) := by
  induction J generalizing B with
  | nil => exact ⟨⟨B,P,.refl _,fun _ h => h,initial,fun _ => rfl⟩⟩
  | cons p J ih =>
    have hp := apart p (by simp)
    let G₁ := L.blockedGuest H B (L.guest p.1)
    let G₂ := L.blockedGuest H B (L.guest p.2)
    let P₁ := L.blockedParent H B (L.parent p.1)
    let P₂ := L.blockedParent H B (L.parent p.2)
    let S := L.saturated H B q
    let W := G₁ ++ G₂ ++ P₁ ++ P₂ ++ S
    have lenB : B.length ≤ L.count := by
      have h := P.leaves.length_le_of_subset (show B.map Bill.leaf ⊆ List.finRange L.count from
        fun j _ => List.mem_finRange j)
      simpa only [List.length_map,List.length_finRange] using h
    have lengthParent (x : Fin v) : (L.blockedParent H B x).length ≤ PC+q+1 := by
      have h := L.blockedParent_length H B x
      have u := L.countPaid_le H P.leaves (fun a => L.parent a == x)
      have w := initial x
      have z' := smallP x
      change L.parentCountPaid H B x ≤ L.parentCount x at u
      omega
    have lenW : W.length ≤ 2*GC+2*(PC+q+1)+z := by
      have g1 := Nat.le_trans (L.blockedGuest_length H P.leaves (L.guest p.1)) (smallG _)
      have g2 := Nat.le_trans (L.blockedGuest_length H P.leaves (L.guest p.2)) (smallG _)
      have p1 := lengthParent (L.parent p.1)
      have p2 := lengthParent (L.parent p.2)
      have s1 := L.saturated_bound H B q z (Nat.lt_of_le_of_lt lenB mass)
      dsimp only [W,G₁,G₂,P₁,P₂,S]
      simp only [List.length_append]
      omega
    obtain ⟨y,yg,yf⟩ := exists_mem_outside (L.jointCandidates_nodup H p.1 p.2)
      (Nat.lt_of_le_of_lt lenW (enough p (by simp)))
    have yg' := (mem_commonCandidates _ _ _ _ _).mp yg
    have law := List.mem_filter.mp yg'.1
    have allowA : L.allowed (L.guest p.1) y = true := (Bool.and_eq_true_iff.mp law.2).1
    have allowB : L.allowed (L.guest p.2) y = true := (Bool.and_eq_true_iff.mp law.2).2
    let a : L.Bill H := ⟨p.1,y,allowA,yg'.2.1⟩
    let b : L.Bill H := ⟨p.2,y,allowB,H.adj_symm yg'.2.2⟩
    have f : y ∉ G₁ ∧ y ∉ G₂ ∧ y ∉ P₁ ∧ y ∉ P₂ ∧ y ∉ S := by
      simpa only [W,List.mem_append,not_or, and_assoc] using yf
    have ids' : (p.1::p.2::(L.pairLeaves J ++ B.map Bill.leaf)).Nodup := ids
    have ai : p.1 ∉ B.map Bill.leaf := fun h =>
      (List.nodup_cons.mp ids').1 (by simp [h])
    have bi : p.2 ∉ B.map Bill.leaf := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp ids').2).1 (by simp [h])
    have paid : L.Paid H (a::b::B) :=
      L.new_bills H P b a rfl (L.apart_symm hp) bi ai f.2.1 f.1 f.2.2.2.1 f.2.2.1
    have perm : (L.pairLeaves J ++ (a::b::B).map Bill.leaf).Perm
        (L.pairLeaves (p::J) ++ B.map Bill.leaf) := by
      change (L.pairLeaves J ++ ([p.1,p.2] ++ B.map Bill.leaf)).Perm
        (([p.1,p.2] ++ L.pairLeaves J) ++ B.map Bill.leaf)
      rw [←List.append_assoc]
      exact List.perm_append_comm.append_right _
    have yq : L.headCount H B y < q := Nat.lt_of_not_ge fun h =>
      f.2.2.2.2 (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
    have inc (x : Fin v) : L.headCount H (a::b::B) x =
        L.headCount H B x + (if y = x then 2 else 0) := by
      by_cases e : y = x <;> simp [headCount,a,b,e] <;> omega
    have ini : ∀ x, L.headCount H (a::b::B) x ≤ q+1 := by
      intro x
      rw [inc]
      by_cases e : y = x
      · subst x
        simp
        omega
      · simpa [e] using initial x
    obtain ⟨R⟩ := ih (a::b::B) paid (perm.nodup_iff.mpr ids) ini
      (fun x hx => apart x (List.mem_cons_of_mem _ hx))
      (fun x hx => enough x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨R.after,R.paid,R.leafStock.trans perm,?_,R.cap,?_⟩⟩
    · exact fun j hj => R.old (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
    · intro x
      rw [R.parity,inc]
      split <;> omega

end BHPT.PathCase.LeafRoster
