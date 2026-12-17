module
public import BHPT.SmallCoreCopyBalancing

@[expose] public section

/-! Long, contiguous first-payment chunks of nearly full proper
matchings. The chunk degree depends on its target size, not on all
the first-payment degree. The first and last partial matchings
incur one extra unit each. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

def hits (test : α→Bool) (E : List α) : Nat := (E.filter test).length

private theorem hits_append (test : α→Bool) (A B : List α) :
    hits test (A++B)=hits test A+hits test B := by simp [hits,List.filter_append]

private theorem hits_sublist (test : α→Bool) {A B : List α} (h : A.Sublist B) :
    hits test A≤hits test B := (h.filter _).length_le

private theorem prefix_cap (rows : List (List α)) (test : α→Bool) (floor : Nat)
    (full : ∀ R∈rows,floor≤R.length) (matchCap : ∀ R∈rows,hits test R≤1)
    (take : Nat) : hits test (rows.flatten.take take)*floor≤take+floor := by
  induction rows generalizing take with
  | nil => simp [hits]
  | cons R rows ih =>
    have room := full R List.mem_cons_self
    have cap := matchCap R List.mem_cons_self
    rw [List.flatten_cons,List.take_append]
    by_cases small : take≤R.length
    · rw [Nat.sub_eq_zero_of_le small,List.take_zero,List.append_nil]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans
        (hits_sublist test (List.take_sublist _ _)) cap)) (by omega)
    · have greater := Nat.le_of_not_ge small
      rw [List.take_of_length_le greater,hits_append,Nat.add_mul]
      have rest := ih (fun A am => full A (List.mem_cons_of_mem _ am))
        (fun A am => matchCap A (List.mem_cons_of_mem _ am)) (take-R.length)
      have rd := Nat.mul_le_mul_right floor cap
      rw [Nat.one_mul] at rd
      omega

/-- Capacity for a contiguous slice of exact original edge copies. -/
theorem contiguous_cap (rows : List (List α)) (test : α→Bool) (floor : Nat)
    (full : ∀ R∈rows,floor≤R.length) (matchCap : ∀ R∈rows,hits test R≤1)
    (start size : Nat) : hits test ((rows.flatten.drop start).take size)*floor≤size+2*floor := by
  induction rows generalizing start size with
  | nil => simp [hits]
  | cons R rows ih =>
    have room := full R List.mem_cons_self
    have cap := matchCap R List.mem_cons_self
    rw [List.flatten_cons,List.drop_append]
    by_cases late : R.length≤start
    · rw [List.drop_of_length_le late,List.nil_append]
      exact ih (fun A am => full A (List.mem_cons_of_mem _ am))
        (fun A am => matchCap A (List.mem_cons_of_mem _ am)) (start-R.length) size
    · have early := Nat.le_of_not_ge late
      rw [Nat.sub_eq_zero_of_le early,List.drop_zero,List.take_append]
      have cap' := Nat.le_trans (hits_sublist test (List.drop_sublist start R)) cap
      let L := R.drop start
      by_cases small : size≤L.length
      · change hits test (L.take size++rows.flatten.take (size-L.length))*floor≤size+2*floor
        rw [Nat.sub_eq_zero_of_le small,List.take_zero,List.append_nil]
        have s := Nat.mul_le_mul_right floor (Nat.le_trans
          (hits_sublist test (List.take_sublist size L)) cap')
        omega
      · change hits test (L.take size++rows.flatten.take (size-L.length))*floor≤size+2*floor
        rw [List.take_of_length_le (Nat.le_of_not_ge small),hits_append,Nat.add_mul]
        have s : hits test L*floor≤1*floor := Nat.mul_le_mul_right floor cap'
        have t := prefix_cap rows test floor (fun A am => full A (List.mem_cons_of_mem _ am))
          (fun A am => matchCap A (List.mem_cons_of_mem _ am)) (size-L.length)
        omega

variable {l r p k : Nat} {G : BipartiteCopies l r p} (C : Plain G k)

def Plain.layers (C : Plain G k) : List (List (Fin p)) :=
  (List.finRange k).map (fun j => bucket (List.finRange p) C.color j)

theorem Plain.layer_partition (C : Plain G k) :
    C.layers.flatten.Perm (List.finRange p) := by
  unfold Plain.layers
  have eq (L : List (Fin k)) :
      (L.map (fun j => bucket (List.finRange p) C.color j)).flatten=
      L.flatMap (fun j => bucket (List.finRange p) C.color j) := by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  rw [eq]
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr
  · intro e
    change e∈(List.finRange k).flatMap (fun j => bucket (List.finRange p) C.color j)↔_
    simp [List.mem_flatMap,bucket]
  · change ((List.finRange k).flatMap (fun j => bucket (List.finRange p) C.color j)).Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => (List.nodup_finRange _).filter _,?_⟩
    apply (List.nodup_finRange k).imp
    intro a b ne e em f fm eq
    subst f
    exact ne ((of_decide_eq_true (List.mem_filter.mp em).2).symm.trans
      (of_decide_eq_true (List.mem_filter.mp fm).2))

private theorem Plain.layer_hit (C : Plain G k) (key : Fin p→Fin a)
    (once : ∀ e f,key e=key f→C.color e=C.color f→e=f)
    (R : List (Fin p)) (rm : R∈C.layers) (x : Fin a) :
    hits (fun e => decide (key e=x)) R≤1 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp rm
  let F := (bucket (List.finRange p) C.color j).filter (fun e => decide (key e=x))
  change F.length≤1
  by_cases empty : F=[]
  · rw [empty,List.length_nil]; decide
  · obtain ⟨e,em⟩ := List.exists_mem_of_ne_nil F empty
    have eq (f : Fin p) (fm : f∈F) : f=e := by
      apply once
      · have a₁ : key f=x := of_decide_eq_true (List.mem_filter.mp fm).2
        have a₂ : key e=x := of_decide_eq_true (List.mem_filter.mp em).2
        exact a₁.trans a₂.symm
      · have a₁ : C.color f=j := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp fm).1).2
        have a₂ : C.color e=j := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp em).1).2
        exact a₁.trans a₂.symm
    have nd : F.Nodup := ((List.nodup_finRange _).filter _).filter _
    exact nd.length_le_of_subset (l₂:=[e]) (fun _ f => List.mem_singleton.mpr (eq _ f))

theorem Plain.layer_left (C : Plain G k) (R : List (Fin p)) (rm : R∈C.layers) (x : Fin l) :
    hits (fun e => decide (G.left e=x)) R≤1 :=
  C.layer_hit G.left C.leftOnce R rm x

theorem Plain.layer_right (C : Plain G k) (R : List (Fin p)) (rm : R∈C.layers) (x : Fin r) :
    hits (fun e => decide (G.right e=x)) R≤1 :=
  C.layer_hit G.right C.rightOnce R rm x

def Plain.chunk (C : Plain G k) (start size : Nat) : List (Fin p) :=
  (C.layers.flatten.drop start).take size

theorem Plain.chunk_degrees (C : Plain G k) (floor start size : Nat)
    (full : ∀ j,floor≤C.copyCount j) :
    (∀ x,(G.restrict (C.chunk start size)).leftDegree x*floor≤size+2*floor) ∧
    (∀ y,(G.restrict (C.chunk start size)).rightDegree y*floor≤size+2*floor) := by
  have every (R : List (Fin p)) (m : R∈C.layers) : floor≤R.length := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact full i
  constructor
  · intro x
    rw [G.restrict_left]
    exact contiguous_cap C.layers (fun e => decide (G.left e=x)) floor every
      (fun R rm => C.layer_left R rm x) start size
  · intro y
    rw [G.restrict_right]
    exact contiguous_cap C.layers (fun e => decide (G.right e=y)) floor every
      (fun R rm => C.layer_right R rm y) start size

theorem Plain.floor_from_equitable (C : Plain G k) (floor : Nat)
    (balanced : ∀ a b,C.copyCount a≤C.copyCount b+1)
    (massRoom : k*floor+k≤p) : ∀ j,floor≤C.copyCount j := by
  intro j
  by_cases zero : floor=0
  · simp [zero]
  · have bound := DegreeLedger.sum_map_le (List.finRange k) C.copyCount
      (fun _ => C.copyCount j+1) (fun a _ => balanced a j)
    change mass (List.finRange k) C.copyCount≤mass (List.finRange k) (fun _ => C.copyCount j+1) at bound
    rw [C.total,mass_const,List.length_finRange,Nat.add_mul,Nat.one_mul] at bound
    have positive : 0<k := Nat.zero_lt_of_lt j.isLt
    have compare : floor*k≤C.copyCount j*k := by
      rw [Nat.mul_comm floor k]
      omega
    exact Nat.le_of_mul_le_mul_right compare positive

end BHPT.SmallCore.BipartiteCopies.Prescribed
