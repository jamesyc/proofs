module
public import BHPT.PathChestLinks

@[expose] public section

/-! From the literal orientation guarantees to a vertex extension
property. A test with k oriented poles loses the factor 2^k
*once*.  All exclusions below concern physical labels, even when
the roles are different. -/

namespace BHPT.PathCase.Engine
variable {b j t P Q r H w k : Nat} {C : Chest b j} {A : Direction b} {E : ArcStock b}

def canSee (E : ArcStock b) (c : Role) (B : List (Site b)) (z : Fin b) :=
  B.all (fun v => linked E (c,z) v)

def countSites (E : ArcStock b) (c : Role) (B : List (Site b)) :=
  (List.finRange b).countP (canSee E c B)

def Admissible (c : Role) (B : List (Site b)) : Prop :=
  B.length ≤ 8 ∧ (B.map Prod.snd).Nodup ∧ ∀ v ∈ B, c ≠ v.1

def original (C : Chest b j) (c : Role) (B : List (Site b))
    (h : Admissible c B) :=
  Literal.test C (B.map (aimed (j:=j) c)) (aimed_lawful _ _ h.2.1)

def RawReach (C : Chest b j) (k : Nat) :=
  ∀ c B (h : Admissible c B), b ≤ k*(original C c B h).raw C

def Reach (E : ArcStock b) (D : Nat) :=
  ∀ c B, Admissible c B → D ≤ countSites E c B

theorem read_links (p : C.Frame A) {c : Role} {B : List (Site b)}
    (h : Admissible c B) :
    (original C c B h).hits A = countSites (full C A) c B := by
  unfold original SideProbe.hits SideProbe.after Literal.test countSites
  apply congrArg (fun q => (List.finRange b).countP q)
  funext z
  dsimp only
  rw [← fired_all]
  apply Bool.eq_iff_iff.mpr
  simp only [canSee,List.all_map,Function.comp_def,List.all_eq_true]
  exact ⟨fun e v hv => (aimed_iff p (h.2.2 v hv) z).mp (e v hv),
    fun e v hv => (aimed_iff p (h.2.2 v hv) z).mpr (e v hv)⟩

theorem reach_arithmetic {d n m : Nat}
    (low : b ≤ k*n) (high : n ≤ 2^d*m + 2^d*(b/w))
    (arity : d ≤ 8) (kp : 0 < k) (room : 512*k ≤ w) :
    b/(512*k) ≤ m := by
  have c : 2^d ≤ 256 := Nat.pow_le_pow_right (by decide) arity
  have l := Nat.mul_le_mul_left k high
  have f := Nat.mul_le_mul_right m c
  have g := Nat.mul_le_mul_right (b/w) c
  have z := Nat.mul_le_mul_left k (Nat.add_le_add f g)
  have e := Nat.le_trans low (Nat.le_trans l z)
  have wc := Nat.le_trans (Nat.mul_le_mul_right (b/w) room) (Nat.mul_div_le b w)
  rw [Nat.mul_add,Nat.mul_left_comm k 256,Nat.mul_left_comm k 256] at e
  rw [Nat.mul_assoc 512] at wc
  have u : b ≤ 512*k*m := by rw [Nat.mul_assoc];omega
  exact Nat.le_trans (Nat.div_le_div_right u)
    (Nat.le_of_eq (Nat.mul_div_cancel_left m (Nat.mul_pos (by decide) kp)))

theorem directed_reach (p : C.Frame A) (k0 : 0 < k) (room : 512*k ≤ w)
    (base : RawReach C k)
    (preserved : ∀ (L : List (Literal b j)) (h : Literal.Lawful L),
      L.length ≤ 8 → (Literal.test C L h).released C A (b/w)) :
    Reach (full C A) (b/(512*k)) := by
  intro c B h
  have l : (B.map (aimed (j:=j) c)).length ≤ 8 := by rw [List.length_map]; exact h.1
  have a := preserved _ (aimed_lawful c B h.2.1) l
  have q : (original C c B h).poles.length ≤ 8 :=
    Nat.le_trans (List.length_filterMap_le ..) l
  rw [← read_links p h]
  exact reach_arithmetic (base c B h) a.left q k0 room

theorem choose_site {D : Nat} (high : Reach E D) (c : Role) (B : List (Site b))
    (h : Admissible c B) (ban : List (Fin b)) (few : ban.length < D) :
    ∃ z ∉ ban, ∀ v ∈ B, linked E (c,z) v = true := by
  let good := (List.finRange b).filter (canSee E c B)
  have m : D ≤ good.length := by
    simpa only [countSites,List.countP_eq_length_filter,good] using high c B h
  by_cases p : good ⊆ ban
  · have q := List.Nodup.length_le_of_subset ((List.nodup_finRange b).filter (canSee E c B)) p
    exact False.elim ((Nat.not_le_of_gt few) (Nat.le_trans m q))
  · apply Classical.byContradiction
    intro none
    apply p
    intro z hz
    by_cases f : z ∈ ban
    · exact f
    · exact False.elim (none ⟨z,f,List.all_eq_true.mp (List.mem_filter.mp hz).2⟩)

end BHPT.PathCase.Engine
