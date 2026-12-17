module
public import BHPT.SmallCoreFactor

@[expose] public section

/-! Decompose an actual regular bipartite copy graph into actual
perfect-matching layers. The layers partition the edge IDs,
so the same physical copy cannot be spent twice. -/

namespace BHPT.SmallCore.BipartiteCopies

variable {l r p : Nat}

def rightDegree (G : BipartiteCopies l r p) (y : Fin r) :=
  (bucket (List.finRange p) G.right y).length

theorem regular_crossing {m : Nat} (G : BipartiteCopies m m p) (d : Nat)
    (left : ∀ x, G.leftDegree x=d) (right : ∀ y, G.rightDegree y=d)
    (X Y : List (Fin m)) (xn : X.Nodup) (yn : Y.Nodup) :
    d*(X.length-Y.length) ≤ (G.crossing X Y).length := by
  let E := List.finRange p
  let A := E.filter fun e => decide (G.left e∈X)
  let B := E.filter fun e => decide (G.right e∈Y)
  let AB := A.filter fun e => decide (G.right e∈Y)
  have ca : A.length=d*X.length := by
    have h := G.left_mass X xn
    have law : G.leftDegree = fun _ => d := funext left
    rw [law,mass_const] at h
    exact h.symm
  have cb : B.length=d*Y.length := by
    have h := mass_bucket Y yn E G.right
    change mass Y G.rightDegree = B.length at h
    have law : G.rightDegree = fun _ => d := funext right
    rw [law,mass_const] at h
    exact h.symm
  have partition := Graph.length_filter_split A (fun e => decide (G.right e∈Y))
  have exact : A.filter (fun e => !decide (G.right e∈Y)) = G.crossing X Y := by
    unfold crossing
    simp [A,E,List.filter_filter,Bool.and_comm]
  rw [exact] at partition
  have sub : AB ⊆ B := by
    intro e he
    obtain ⟨hA,hY⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hA).1,hY⟩
  have ndAB : AB.Nodup := ((List.nodup_finRange p).filter _).filter _
  have len := ndAB.length_le_of_subset sub
  change AB.length ≤ B.length at len
  change AB.length + (G.crossing X Y).length = A.length at partition
  by_cases h : X.length≤Y.length
  · simp [Nat.sub_eq_zero_of_le h]
  · have split : (X.length-Y.length)+Y.length=X.length := by omega
    have scaled := congrArg (fun n => d*n) split
    rw [Nat.mul_add] at scaled
    omega

def restrict (G : BipartiteCopies l r p) (L : List (Fin p)) :
    BipartiteCopies l r L.length where
  left i := G.left (L.get i)
  right i := G.right (L.get i)

private theorem map_complete_index (L : List α) :
    (List.finRange L.length).map L.get = L := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem mapped_bucket {m : Nat} (f : α→β) (key : β→Fin m) (L : List α) (x : Fin m) :
    (bucket (L.map f) key x).length = (bucket L (key ∘ f) x).length := by
  rw [bucket,List.filter_map,List.length_map]
  rfl

theorem restrict_left (G : BipartiteCopies l r p) (L : List (Fin p)) (x : Fin l) :
    (G.restrict L).leftDegree x = (bucket L G.left x).length := by
  change (bucket (List.finRange L.length) (G.left ∘ L.get) x).length = _
  rw [← mapped_bucket,map_complete_index]

theorem restrict_right (G : BipartiteCopies l r p) (L : List (Fin p)) (x : Fin r) :
    (G.restrict L).rightDegree x = (bucket L G.right x).length := by
  change (bucket (List.finRange L.length) (G.right ∘ L.get) x).length = _
  rw [← mapped_bucket,map_complete_index]

private theorem bucket_partition {m : Nat} (A B C : List α) (perm : (A++B).Perm C)
    (key : α→Fin m) (x : Fin m) :
    (bucket A key x).length + (bucket B key x).length = (bucket C key x).length := by
  have h := (perm.filter (fun e => decide (key e=x))).length_eq
  simpa [bucket,List.filter_append] using h

structure Layers (G : BipartiteCopies l r p) (d : Nat) where
  matching : List (List (Fin p))
  number : matching.length=d
  partitions : matching.flatten.Perm (List.finRange p)
  leftOnce : ∀ L∈matching, ∀ x, (bucket L G.left x).length=1
  rightOnce : ∀ L∈matching, ∀ y, (bucket L G.right y).length=1

theorem layer_copies_distinct {G : BipartiteCopies l r p} {d : Nat} (D : G.Layers d) :
    D.matching.flatten.Nodup := D.partitions.symm.nodup (List.nodup_finRange _)

/-- König factorization, proved here from the integral cut theorem. -/
theorem regular_layers {m p : Nat} (G : BipartiteCopies m m p) (d : Nat)
    (left : ∀ x, G.leftDegree x=d) (right : ∀ y, G.rightDegree y=d) :
    Nonempty (G.Layers d) := by
  induction d generalizing p with
  | zero =>
    have none : p=0 := by
      by_cases zero : p=0
      · exact zero
      · let e : Fin p := ⟨0,Nat.pos_of_ne_zero zero⟩
        have hit : e∈bucket (List.finRange p) G.left (G.left e) :=
          (mem_bucket ..).mpr ⟨List.mem_finRange _,rfl⟩
        have h := List.length_pos_of_mem hit
        change 0<G.leftDegree (G.left e) at h
        rw [left] at h
        exact False.elim (Nat.lt_irrefl _ h)
    subst p
    exact ⟨⟨[],rfl,List.Perm.refl _,by simp,by simp⟩⟩
  | succ d ih =>
    have cut (X Y : List (Fin m)) (xn : X.Nodup) (yn : Y.Nodup) :
        1*(X.length-Y.length) ≤ (G.crossing X Y).length :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega))
        (regular_crossing G (d+1) left right X Y xn yn)
    obtain ⟨F⟩ := G.regular_factor 1 cut
    let E := List.finRange p
    let R := Hall.without E F.copies
    have dropped : (F.copies++R).Perm E :=
      Hall.perm_without (List.nodup_finRange _) F.unique (fun x _ => List.mem_finRange x)
    let G' := G.restrict R
    have lo (x : Fin m) : G'.leftDegree x = d := by
      rw [restrict_left]
      have total := bucket_partition F.copies R E dropped G.left x
      have taken := F.leftExact x
      have full := left x
      change (bucket E G.left x).length=d+1 at full
      omega
    have ro (y : Fin m) : G'.rightDegree y = d := by
      rw [restrict_right]
      have total := bucket_partition F.copies R E dropped G.right y
      have taken := F.rightExact y
      have full := right y
      change (bucket E G.right y).length=d+1 at full
      omega
    obtain ⟨B⟩ := ih G' lo ro
    let M := B.matching.map fun L => L.map R.get
    have numb : M.length=d := by simpa [M] using B.number
    have perm : M.flatten.Perm R := by
      have hp := B.partitions.map R.get
      rw [map_complete_index R] at hp
      simpa only [M,List.map_flatten] using hp
    refine ⟨⟨F.copies::M,by simp [numb],?_,?_,?_⟩⟩
    · change (F.copies++M.flatten).Perm E
      exact (List.Perm.append_left F.copies perm).trans dropped
    · intro L he x
      rcases List.mem_cons.mp he with rfl | h
      · exact F.leftExact x
      · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
        rw [mapped_bucket]
        exact B.leftOnce P hP x
    · intro L he y
      rcases List.mem_cons.mp he with rfl | h
      · exact F.rightExact y
      · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
        rw [mapped_bucket]
        exact B.rightOnce P hP y

end BHPT.SmallCore.BipartiteCopies
