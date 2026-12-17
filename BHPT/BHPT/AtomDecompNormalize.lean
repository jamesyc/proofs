module
public import BHPT.Padding
public import BHPT.Rejoin
public import BHPT.SmallCoreNormalize
public import BHPT.SmallCorePassive
public import BHPT.Rooting

@[expose] public section

/-! Normalize before choosing a stock, not after. The wedge may
touch a degree-two vertex or a leaf-parent class, so one must not
assert preservation of the original chosen bare paths or leaves.
The normalized family is the actual guest input to all three cases. -/

namespace BHPT
namespace SmallCore

theorem long_budget (size : Fin m → Nat) (n : Nat)
    (oneShort : ∀ i j, size i≤n/2 → size j≤n/2 → i=j) :
    (m-1)*(n+1) ≤ 2*Series size := by
  let E := List.finRange m
  let pred : Fin m→Bool := fun i => decide (size i≤n/2)
  let S := E.filter pred
  let L := E.filter fun i => !pred i
  have part : S.length+L.length=m := by
    have h := Graph.length_filter_split E pred
    simpa only [S,L,E,List.length_finRange] using h
  have atMost : S.length≤1 := by
    by_cases empty : S=[]
    · simp [empty]
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
      have sx : size x≤n/2 := of_decide_eq_true (List.mem_filter.mp hx).2
      have singleton : S ⊆ [x] := by
        intro y hy
        have sy : size y≤n/2 := of_decide_eq_true (List.mem_filter.mp hy).2
        simpa only [List.mem_singleton] using oneShort y x sy sx
      have nd : S.Nodup := (List.nodup_finRange _).filter _
      simpa only [List.length_singleton] using nd.length_le_of_subset singleton
  have bulk : (m-1)≤L.length := by omega
  have massLong : (n+1)*L.length ≤ 2*mass L size := by
    have h := DegreeLedger.sum_map_le L (fun _ => n+1) (fun i => 2*size i) (by
      intro i hi
      have v : ¬size i≤n/2 := by simpa [pred] using (List.mem_filter.mp hi).2
      omega)
    change mass L (fun _ => n+1)≤mass L (fun i => 2*size i) at h
    rwa [mass_const,mass_scale] at h
  have smallLoss : mass L size≤Series size := by
    change (((E.filter fun i => !pred i).map size).sum) ≤ _
    rw [DegreeLedger.sum_filter_as_weight]
    have h := DegreeLedger.sum_map_le E (fun i => if !pred i then size i else 0)
       size (fun i _ => by split <;> omega)
    change _ ≤ mass E size at h
    simpa [E,mass_finRange] using h
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left (n+1) bulk)
    (Nat.le_trans massLong (Nat.mul_le_mul_left 2 smallLoss))


end SmallCore

structure NormalStock {m : Nat} (n : Nat) (F : Family m) : Prop where
  positive : 1≤n
  bounded : ∀ i,(F i).size≤n
  full : totalEdges F=hostBudget n
  oneShort : ∀ {i j}, (F i).size≤n/2 → (F j).size≤n/2 → i=j
  lower : hostOrder n≤m
  upper : m≤2*hostOrder n

namespace NormalStock
variable {m n : Nat} {F : Family m}

theorem fits (h : NormalStock n F) : Fits n F := ⟨h.bounded,Nat.le_of_eq h.full⟩

theorem order (h : NormalStock n F) (i) : (F i).order≤n+1 := by
  rw [Tree.order_eq_size_add_one]
  exact Nat.succ_le_succ (h.bounded i)

theorem within (h : NormalStock n F) (i) : (F i).order≤hostOrder n :=
  Nat.le_trans (h.order i) (by unfold hostOrder;omega)

theorem of_complete (hn : 1≤n) (bound : ∀ i,(F i).size≤n)
    (full : totalEdges F=hostBudget n) (short : ∀ {i j},(F i).size≤n/2 → (F j).size≤n/2 → i=j) :
    NormalStock n F := by
  have mass : Series (fun i => (F i).size)=hostOrder n*n :=
    full.trans (Nat.mul_comm _ _)
  constructor
  · exact hn
  · exact bound
  · exact full
  · exact short
  · have h := series_le (fun i => (F i).size) (fun _ => n) bound
    rw [mass,SmallCore.series_const] at h
    exact Nat.le_of_mul_le_mul_right h hn
  · have h := SmallCore.long_budget (fun i => (F i).size) n (fun _ _ => short)
    rw [mass,←Nat.mul_assoc] at h
    by_cases b : m≤2*hostOrder n
    · exact b
    exfalso
    have u : 2*hostOrder n ≤ m-1 := by omega
    have d := Nat.le_trans (Nat.mul_le_mul_right (n+1) u) h
    rw [Nat.mul_succ] at d
    unfold hostOrder at d
    omega

/-- A common reservoir estimate for leaf parents and packed bare
paths. Both the stock and the number of rich guests scale with N.
All constants are integer expressions; no appeal to eventuality. -/
theorem rich (h : NormalStock n F) (c : Nat) (f : Fin m → Nat)
    (cap : ∀ i,f i≤hostOrder n) (supply : hostBudget n≤162*c*Series f) :
    hostOrder n ≤ 972*c*((List.finRange m).filter
      (fun i => decide (hostOrder n≤1944*c*f i))).length := by
  let N := hostOrder n
  let E := List.finRange m
  let ok : Fin m → Bool := fun i => decide (N≤1944*c*f i)
  let pool := E.filter ok
  let low := E.filter (fun i => !ok i)
  have total : SmallCore.mass pool f+SmallCore.mass low f=Series f := by
    have p : (pool++low).Perm E := List.filter_append_perm ok E
    rw [←SmallCore.mass_finRange]
    exact (by simpa [SmallCore.mass] using (p.map f).sum_nat)
  have save : SmallCore.mass pool f≤N*pool.length := by
    have p := DegreeLedger.sum_map_le pool f (fun _ => N) (fun i _ => cap i)
    change SmallCore.mass pool f≤SmallCore.mass pool (fun _ => N) at p
    rwa [SmallCore.mass_const] at p
  have loss : 1944*c*SmallCore.mass low f ≤ 2*(N*N) := by
    have p := DegreeLedger.sum_map_le low (fun i => 1944*c*f i) (fun _ => N) (by
      intro i a
      have out : ¬N≤1944*c*f i := by simpa [ok] using (List.mem_filter.mp a).2
      omega)
    change SmallCore.mass low (fun i => 1944*c*f i)≤SmallCore.mass low (fun _ => N) at p
    rw [SmallCore.mass_scale,SmallCore.mass_const] at p
    have l : low.length≤2*N := by
      have le : low.length≤E.length := List.length_filter_le _ _
      exact Nat.le_trans le (by simpa [E,N] using h.upper)
    exact Nat.le_trans p (by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left N l)
  have ng : N≤3*n := by have := h.positive;unfold N hostOrder;omega
  have budget : N*N≤3*(162*c*Series f) := by
    have q := Nat.mul_le_mul_right N ng
    rw [Nat.mul_assoc] at q
    exact Nat.le_trans q (Nat.mul_le_mul_left 3 supply)
  have bound := Nat.mul_le_mul_left (1944*c) save
  have e : 1944*c*Series f=12*(162*c*Series f) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
  have e' : 1944*c*(N*pool.length) = 2*((972*c*pool.length)*N) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc, Nat.mul_right_comm (1944*c) N, ←Nat.mul_assoc 2 972 c]
  rw [←total,Nat.mul_add] at e
  rw [←total] at budget
  rw [e'] at bound
  have enough : N*N ≤ (972*c*pool.length)*N := by omega
  exact Nat.le_of_mul_le_mul_right enough (by unfold N hostOrder;omega)

theorem nontrivial (h : NormalStock n F) (large : 3≤n) :
    hostOrder n-1 ≤ ((List.finRange m).filter (fun i => decide (2≤(F i).size))).length := by
  let E := List.finRange m
  let ok := fun i => decide (2≤(F i).size)
  let B := E.filter (fun i => !ok i)
  have small : ∀ i∈B,(F i).size≤n/2 := by
    intro i m
    have u : ¬2≤(F i).size := by simpa [ok] using (List.mem_filter.mp m).2
    omega
  have b : B.length≤1 := by
    by_cases z : B=[]
    · rw [z];exact Nat.zero_le _
    obtain ⟨i,a⟩ := List.exists_mem_of_ne_nil _ z
    have sub : B⊆[i] := fun _ m => List.mem_singleton.mpr (h.oneShort (small _ m) (small i a))
    have nd : B.Nodup := (List.nodup_finRange _).filter _
    exact nd.length_le_of_subset sub
  have p : (E.filter ok).length+B.length=m := by
    rw [←List.length_append,(List.filter_append_perm ok E).length_eq,List.length_finRange]
  change _≤(E.filter ok).length
  have := h.lower
  omega

end NormalStock

def NormalCoreBranch (c n : Nat) : Prop :=
  ∀ {m} (F : Family m), NormalStock n F → c*coreStock F≤n*n → Nonempty (Packing n F)

def NormalLeafBranch (c n : Nat) : Prop :=
  ∀ {m} (F : Family m), NormalStock n F → hostBudget n≤162*c*leafStock F →
    Nonempty (Packing n F)

def NormalPathBranch (c n : Nat) : Prop :=
  ∀ {m} (F : Family m) (P : (i : Fin m)→BarePacking (F i)), NormalStock n F →
    hostBudget n≤162*c*bareStock F P → Nonempty (Packing n F)

/-- Saturate, coalesce, split, then restrict the host embeddings
to the true edge occurrences of the input family. -/
theorem normal_join_at (n c : Nat) (hn : 1≤n) (core : NormalCoreBranch c n)
    (leaf : NormalLeafBranch c n) (path : NormalPathBranch c n) : BHPTAt n := by
  apply of_exact hn
  intro m F fits full
  obtain ⟨R⟩ := SmallCore.normalize_unrestricted F n fits.1
  have h := NormalStock.of_complete hn R.bounded (R.edgeMass.trans full) R.atMostOneShort
  obtain ⟨P,stock⟩ := aggregate R.family Tree.vertex_stock
  have finish : Nonempty (Packing n R.family) := by
    rcases split_counts n c _ _ _ hn stock with a|b|d
    · exact core _ h a
    · exact leaf _ h b
    · exact path _ P h d
  obtain ⟨A⟩ := finish
  exact ⟨R.restore.restore A⟩

/-- A closed constructor for a common cutoff, taking the three
positive integer thresholds and not selecting from an existential. -/
def normalizedCutoff (nc ns np : Nat) := max 1 (max nc (max ns np))

theorem normal_join (c nc ns np : Nat)
    (core : ∀ n,nc≤n→NormalCoreBranch c n)
    (leaf : ∀ n,ns≤n→NormalLeafBranch c n)
    (path : ∀ n,np≤n→NormalPathBranch c n) :
    ∀ n,normalizedCutoff nc ns np≤n→BHPTAt n := by
  intro n h
  unfold normalizedCutoff at h
  exact normal_join_at n c (by omega) (core n (by omega)) (leaf n (by omega)) (path n (by omega))

end BHPT
