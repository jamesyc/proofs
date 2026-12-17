module
public import BHPT.SmallCorePrescribedTerminal

@[expose] public section

/-! Literal coverage inequalities for the §6 no-switch obstruction. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b p : Nat} {G : BipartiteCopies b b p} {L : Fin b→Fin b→Prop}
variable {C : Paint G L} {want : Fin b→Nat}

def Paint.fiber (C : Paint G L) (j : Fin b) : List (Fin p) :=
  bucket (List.finRange p) C.color j

theorem Paint.fiber_mem (C : Paint G L) {j : Fin b} {e : Fin p} :
    e∈C.fiber j ↔ C.color e=j := by simp [Paint.fiber,bucket]

theorem Paint.count_le (C : Paint G L) (j : Fin b) : C.count j≤b := by
  have nd : ((C.fiber j).map G.left).Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange p).filter _).imp_of_mem
    intro e f he hf ne ends
    exact ne (C.leftOnce e f ends ((C.fiber_mem.mp he).trans (C.fiber_mem.mp hf).symm))
  have h := nd.length_le_of_subset (l₂:=List.finRange b) (fun {_} _ => List.mem_finRange _)
  simpa only [Paint.fiber,Paint.count,List.length_map,List.length_finRange] using h

noncomputable def forbiddenSide (L : Fin b→Fin b→Prop) (j : Fin b) : List (Fin b) := by
  classical exact (List.finRange b).filter (fun x => decide (¬L x j))

noncomputable def forbiddenColors (L : Fin b→Fin b→Prop) (x : Fin b) : List (Fin b) := by
  classical exact (List.finRange b).filter (fun j => decide (¬L x j))

namespace ClosedDeficit

variable (S : ClosedDeficit C want)

theorem leftND : S.A.Nodup :=
  (List.nodup_append.mp (S.partition.nodup_iff.mpr (List.nodup_finRange _))).1

theorem rightND : S.B.Nodup :=
  (List.nodup_append.mp (S.partition.nodup_iff.mpr (List.nodup_finRange _))).2.1

theorem apart {i} (a : i∈S.A) (f : i∈S.B) : False :=
  (List.nodup_append.mp (S.partition.nodup_iff.mpr (List.nodup_finRange _))).2.2
    i a i f rfl

theorem either (i : Fin b) : i∈S.A ∨ i∈S.B := by
  exact List.mem_append.mp (S.partition.mem_iff.mpr (List.mem_finRange _))

theorem count_partition : S.A.length+S.B.length=b := by
  simpa using S.partition.length_eq

noncomputable def load (I : List (Fin b)) : List (Fin p) := by
  classical
  exact (List.finRange p).filter (fun e => decide (C.color e∈I))

theorem mem_load {I : List (Fin b)} {e : Fin p} :
    e∈load (C:=C) I ↔ C.color e∈I := by
  classical simp [load]

theorem load_sum (I : List (Fin b)) (nd : I.Nodup) :
    (load (C:=C) I).length=mass I C.count := by
  unfold load Paint.count
  rw [mass_bucket _ nd]

private theorem flat_le {α β : Type} (X : List α) (f : α→List β) (d : Nat)
    (cap : ∀ x∈X,(f x).length≤d) : (X.flatMap f).length≤X.length*d := by
  have reg := DegreeLedger.sum_map_le X (fun x => (f x).length) (fun _ => d) cap
  rw [List.length_flatMap]
  change mass X (fun x => (f x).length) ≤ _
  change mass X (fun x => (f x).length)≤mass X (fun _ => d) at reg
  rw [mass_const,Nat.mul_comm d] at reg
  exact reg

/-- The complement must be large: every guest-colored copy is covered
by a forbidden left star, an endpoint star of the deficient color,
or a color in the complement. -/
theorem losing_side_lower (j : Fin b) (jB : j∈S.B)
    (D F : Nat) (dleft : ∀ x,G.leftDegree x≤D) (dright : ∀ y,G.rightDegree y≤D)
    (forbid : (forbiddenSide L j).length≤F) :
    p≤(2*C.count j+F)*D+S.B.length*b := by
  classical
  let E := List.finRange p
  let X := forbiddenSide L j
  let U := (C.fiber j).flatMap (fun e => bucket E G.left (G.left e))
  let V := (C.fiber j).flatMap (fun e => bucket E G.right (G.right e))
  let W := X.flatMap (fun x => bucket E G.left x)
  let Q := load (C:=C) S.B
  have u : U.length≤(C.count j)*D := flat_le _ _ _ (fun e _ => dleft (G.left e))
  have v : V.length≤(C.count j)*D := flat_le _ _ _ (fun e _ => dright (G.right e))
  have w : W.length≤F*D := Nat.le_trans (flat_le _ _ _ (fun x _ => dleft x))
    (Nat.mul_le_mul_right D (show X.length≤F from forbid))
  have q : Q.length≤S.B.length*b := by
    rw [load_sum S.B S.rightND]
    have h := DegreeLedger.sum_map_le S.B C.count (fun _ => b) (fun i _ => C.count_le i)
    change mass S.B C.count≤mass S.B (fun _ => b) at h
    rwa [mass_const,Nat.mul_comm b] at h
  have cover : E⊆U++V++W++Q := by
    intro e _
    rcases S.either (C.color e) with a | z
    · have no := S.closed (C.color e) a j jB
      by_cases lawful : L (G.left e) j
      · have conf : ∃ f,C.color f=j ∧ (G.left e=G.left f ∨ G.right e=G.right f) := by
          apply Classical.byContradiction
          intro missing
          exact no ⟨e,rfl,lawful,fun f eq =>
            ⟨fun h => missing ⟨f,eq,.inl h.symm⟩,fun h => missing ⟨f,eq,.inr h.symm⟩⟩⟩
        obtain ⟨f,fc,lc | rc⟩ := conf
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨f,C.fiber_mem.mpr fc,by simp [bucket,E,lc]⟩)))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨f,C.fiber_mem.mpr fc,by simp [bucket,E,rc]⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨G.left e,by simp [X,forbiddenSide,lawful],by simp [bucket,E]⟩))
    · exact List.mem_append_right _ (mem_load.mpr z)
  have card := (List.nodup_finRange p).length_le_of_subset cover
  rw [List.length_finRange,List.length_append,List.length_append,List.length_append] at card
  rw [Nat.add_mul,Nat.mul_assoc,show 2*(C.count j*D)=(C.count j*D)+(C.count j*D) by omega]
  omega

noncomputable def leftA (x : Fin b) : Nat := (bucket (load (C:=C) S.A) G.left x).length
noncomputable def rightA (y : Fin b) : Nat := (bucket (load (C:=C) S.A) G.right y).length

private theorem split_at (key : Fin p→Fin b) (x : Fin b) :
    (bucket (load (C:=C) S.A) key x).length+(bucket (load (C:=C) S.B) key x).length =
      (bucket (List.finRange p) key x).length := by
  classical
  have ba : bucket (load (C:=C) S.A) key x =
      (bucket (List.finRange p) key x).filter (fun e => decide (C.color e∈S.A)) := by
    simp only [load,bucket,List.filter_filter]
    congr 1
    funext e
    exact Bool.and_comm ..
  have bb : bucket (load (C:=C) S.B) key x =
      (bucket (List.finRange p) key x).filter (fun e => !decide (C.color e∈S.A)) := by
    simp only [load,bucket,List.filter_filter]
    congr 1
    funext e
    rw [Bool.and_comm]
    have eq : C.color e∈S.B ↔ C.color e∉S.A :=
      ⟨fun hb ha => S.apart ha hb,fun ha => (S.either _).resolve_left ha⟩
    by_cases h : C.color e∈S.A
    · simp [h,show C.color e∉S.B from fun hb => S.apart h hb]
    · simp [h,eq.mpr h]
  rw [ba,bb]
  exact Graph.length_filter_split _ _

/-- All complement colors are blocked on an overflow-colored copy.
The counted endpoint degrees inside the overflow set are additional,
disjoint color uses, and cannot contribute to that blocking. -/
theorem endpoint_pressure {e : Fin p} (em : e∈load (C:=C) S.A)
    (D F : Nat) (dleft : ∀ x,G.leftDegree x≤D) (dright : ∀ y,G.rightDegree y≤D)
    (forbid : (forbiddenColors L (G.left e)).length≤F) :
    S.B.length+S.leftA (G.left e)+S.rightA (G.right e)≤2*D+F := by
  classical
  let E := load (C:=C) S.B
  let U := (bucket E G.left (G.left e)).map C.color
  let V := (bucket E G.right (G.right e)).map C.color
  let W := forbiddenColors L (G.left e)
  have cover : S.B⊆U++V++W := by
    intro j hj
    have no := S.closed _ (mem_load.mp em) j hj
    by_cases lawful : L (G.left e) j
    · have conf : ∃ f,C.color f=j ∧ (G.left e=G.left f ∨ G.right e=G.right f) := by
        apply Classical.byContradiction
        intro missing
        exact no ⟨e,rfl,lawful,fun f eq =>
          ⟨fun h => missing ⟨f,eq,.inl h.symm⟩,fun h => missing ⟨f,eq,.inr h.symm⟩⟩⟩
      obtain ⟨f,fc,lc | rc⟩ := conf
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨mem_load.mpr (fc.symm ▸ hj),by simp [lc]⟩,fc⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨mem_load.mpr (fc.symm ▸ hj),by simp [rc]⟩,fc⟩))
    · exact List.mem_append_right _ (by simp [W,forbiddenColors,lawful])
  have a := S.rightND.length_le_of_subset cover
  rw [List.length_append,List.length_append] at a
  have le := S.split_at G.left (G.left e)
  have ri := S.split_at G.right (G.right e)
  change S.leftA (G.left e)+(bucket E G.left (G.left e)).length=G.leftDegree (G.left e) at le
  change S.rightA (G.right e)+(bucket E G.right (G.right e)).length=G.rightDegree (G.right e) at ri
  change _≤U.length+V.length+W.length at a
  have u : U.length=(bucket E G.left (G.left e)).length := List.length_map ..
  have v : V.length=(bucket E G.right (G.right e)).length := List.length_map ..
  have w : W.length≤F := forbid
  have g := dleft (G.left e)
  have h := dright (G.right e)
  omega

end ClosedDeficit
end BHPT.SmallCore.BipartiteCopies.Prescribed
