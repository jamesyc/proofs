module
public import Std

@[expose] public section

/-! A finite system-of-distinct-representatives theorem over explicit
duplicate-free lists. Tight subsets are factored before any choice of
a compulsory matching edge. No black-box finite matching is assumed. -/
namespace BHPT.SmallCore.Hall

universe u v
variable {α : Type u} {β : Type v}
variable [DecidableEq α] [DecidableEq β]

def without (L K : List α) : List α :=
  L.filter fun x => decide (x ∉ K)

@[simp] theorem mem_without {L K : List α} {x : α} :
    x ∈ without L K ↔ x ∈ L ∧ x ∉ K := by simp [without]

theorem without_nodup {L K : List α} (nd : L.Nodup) :
    (without L K).Nodup := nd.filter _

theorem disjoint_concat {P S L : List α} (a : P.Nodup) (b : S.Nodup)
    (outside : S ⊆ without L P) : (P++S).Nodup := by
  refine List.nodup_append.mpr ⟨a,b,?_⟩
  intro x hx y hy eq
  exact (mem_without.mp (outside hy)).2 (eq ▸ hx)

theorem perm_without {L K : List α} (nd : L.Nodup) (kd : K.Nodup) (sub : K ⊆ L) :
    (K ++ without L K).Perm L := by
  have a : (K ++ without L K).Nodup :=
    disjoint_concat kd (without_nodup nd) (fun _ h => h)
  exact (List.perm_ext_iff_of_nodup a nd).mpr (by
    intro x
    rw [List.mem_append,mem_without]
    constructor
    · rintro (hx | ⟨hx,_⟩)
      · exact sub hx
      · exact hx
    · intro hx
      by_cases hk : x ∈ K
      · exact .inl hk
      · exact .inr ⟨hx,hk⟩)


theorem length_without {L K : List α} (nd : L.Nodup) (kd : K.Nodup) (sub : K ⊆ L) :
    K.length + (without L K).length = L.length := by
  simpa only [List.length_append] using (perm_without nd kd sub).length_eq

def neighbors (r : α → β → Prop) [DecidableRel r] (L : List α) (R : List β) : List β :=
  R.filter fun y => L.any fun x => decide (r x y)

omit [DecidableEq α] [DecidableEq β] in
theorem mem_neighbors (r : α → β → Prop) [DecidableRel r] {L : List α}
    {R : List β} {y : β} :
    y ∈ neighbors r L R ↔ y ∈ R ∧ ∃ x ∈ L, r x y := by
  simp [neighbors,List.any_eq_true]

omit [DecidableEq α] [DecidableEq β] in
theorem neighbors_nodup (r : α → β → Prop) [DecidableRel r]
    (L : List α) {R : List β} (nd : R.Nodup) :
    (neighbors r L R).Nodup := nd.filter _

omit [DecidableEq α] in
theorem neighbors_concat_length (r : α → β → Prop) [DecidableRel r]
    (P S : List α) (B : List β) (nd : B.Nodup) :
    (neighbors r (P++S) B).length =
      (neighbors r P B).length + (neighbors r S (without B (neighbors r P B))).length := by
  let K := neighbors r P B
  let Q := neighbors r S (without B K)
  have sub : Q ⊆ without B K := fun _ h => ((mem_neighbors r).mp h).1
  have ndK : K.Nodup := neighbors_nodup _ _ nd
  have ndQ : Q.Nodup := neighbors_nodup _ _ (without_nodup nd)
  have ds := disjoint_concat ndK ndQ sub
  have res := (List.perm_ext_iff_of_nodup (neighbors_nodup r (P++S) nd) ds).mpr (by
    intro b
    rw [mem_neighbors,List.mem_append]
    change (b ∈ B ∧ ∃ x ∈ P++S, r x b) ↔ b ∈ K ∨ b ∈ Q
    constructor
    · rintro ⟨hb,x,hx,rxb⟩
      by_cases hk : b ∈ K
      · exact .inl hk
      · rcases List.mem_append.mp hx with hp | hs
        · exact False.elim (hk ((mem_neighbors r).mpr ⟨hb,x,hp,rxb⟩))
        · exact .inr ((mem_neighbors r).mpr ⟨mem_without.mpr ⟨hb,hk⟩,x,hs,rxb⟩)
    · rintro (hb | hb)
      · obtain ⟨hi,x,hx,rel⟩ := (mem_neighbors r).mp hb
        exact ⟨hi,x,List.mem_append_left _ hx,rel⟩
      · obtain ⟨hi,x,hx,rel⟩ := (mem_neighbors r).mp hb
        exact ⟨(mem_without.mp hi).1,x,List.mem_append_right _ hx,rel⟩)
  simpa only [List.length_append] using res.length_eq

structure Selection (r : α → β → Prop) (A : List α) (B : List β) where
  pick : {a // a ∈ A} → β
  legal : ∀ a, pick a ∈ B ∧ r a.val (pick a)
  injective : ∀ {a a'}, pick a = pick a' → a = a'

/-- Split on the actual left membership. The right pallets are disjoint
by the literal complement, so no new collision can cross the join. -/
def join {r : α → β → Prop} {A P : List α} {B K : List β}
    (cap : K ⊆ B) (a : Selection r P K)
    (b : Selection r (without A P) (without B K)) : Selection r A B := by
  let next (x : {a // a ∈ A}) : β :=
    if hx : x.val ∈ P then a.pick ⟨x.val,hx⟩
    else b.pick ⟨x.val,mem_without.mpr ⟨x.property,hx⟩⟩
  refine ⟨next,?_,?_⟩
  · intro x
    by_cases hx : x.val ∈ P
    · rw [show next x = a.pick ⟨x.val,hx⟩ from dite_eq_left hx]
      have hxL := a.legal ⟨x.val,hx⟩
      exact ⟨cap hxL.1,hxL.2⟩
    · rw [show next x = b.pick ⟨x.val,mem_without.mpr ⟨x.property,hx⟩⟩
           from dite_eq_right hx]
      have hxL := b.legal ⟨x.val,mem_without.mpr ⟨x.property,hx⟩⟩
      exact ⟨(mem_without.mp hxL.1).1,hxL.2⟩
  · intro x y eq
    change next x = next y at eq
    by_cases hx : x.val ∈ P <;> by_cases hy : y.val ∈ P
    · simp only [next,dite_eq_left hx,dite_eq_left hy] at eq
      exact Subtype.ext (congrArg (fun z : {z // z∈P} => z.val) (a.injective eq))
    · simp only [next,dite_eq_left hx,dite_eq_right hy] at eq
      have h₁ := (a.legal ⟨x.val,hx⟩).1
      have h₂ := (mem_without.mp (b.legal ⟨y.val,mem_without.mpr ⟨y.property,hy⟩⟩).1).2
      exact False.elim (h₂ (eq ▸ h₁))
    · simp only [next,dite_eq_right hx,dite_eq_left hy] at eq
      have h₁ := (a.legal ⟨y.val,hy⟩).1
      have h₂ := (mem_without.mp (b.legal ⟨x.val,mem_without.mpr ⟨x.property,hx⟩⟩).1).2
      exact False.elim (h₂ (eq.symm ▸ h₁))
    · simp only [next,dite_eq_right hx,dite_eq_right hy] at eq
      exact Subtype.ext (congrArg (fun z : {z // z∈without A P} => z.val) (b.injective eq))

def singleton {r : α → β → Prop} {a : α} {b : β} (h : r a b) :
    Selection r [a] [b] := by
  refine ⟨fun _ => b,fun x => ⟨by simp,?_⟩,?_⟩
  · have eq : x.val = a := by simpa using x.property
    exact eq.symm ▸ h
  · intro x y _
    have hx : x.val = a := by simpa using x.property
    have hy : y.val = a := by simpa using y.property
    exact Subtype.ext (hx.trans hy.symm)

def CutCondition (r : α → β → Prop) [DecidableRel r] (A : List α) (B : List β) : Prop :=
  ∀ S : List α, S.Nodup → S ⊆ A → S.length ≤ (neighbors r S B).length

omit [DecidableEq α] [DecidableEq β] in
private theorem empty_selection (r : α → β → Prop) (B : List β) :
    Nonempty (Selection r [] B) := by
  exact ⟨⟨fun x => False.elim (List.not_mem_nil x.property),
    fun x => False.elim (List.not_mem_nil x.property),
    fun {x} {_} _ => False.elim (List.not_mem_nil x.property)⟩⟩

private theorem solve_fuel (r : α → β → Prop) [DecidableRel r]
    (fuel : Nat) (A : List α) (B : List β) (limit : A.length ≤ fuel)
    (a : A.Nodup) (b : B.Nodup) (cuts : CutCondition r A B) :
    Nonempty (Selection r A B) := by
  classical
  induction fuel generalizing A B with
  | zero =>
    have empty : A = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [empty] using empty_selection r B
  | succ fuel ih =>
    by_cases empty : A = []
    · simpa [empty] using empty_selection r B
    by_cases tight : ∃ P, P.Nodup ∧ P ⊆ A ∧ 0<P.length ∧ P.length<A.length ∧
        (neighbors r P B).length = P.length
    · obtain ⟨P,pd,sub,p0,pA,eq⟩ := tight
      let K := neighbors r P B
      let A' := without A P
      let B' := without B K
      have kd : K.Nodup := neighbors_nodup _ _ b
      have leftCut : CutCondition r P K := by
        intro S sd sP
        have q := cuts S sd (fun _ h => sub (sP h))
        have contained : neighbors r S B ⊆ neighbors r S K := by
          intro y hy
          obtain ⟨hb,x,hx,hr⟩ := (mem_neighbors r).mp hy
          exact (mem_neighbors r).mpr ⟨(mem_neighbors r).mpr ⟨hb,x,sP hx,hr⟩,x,hx,hr⟩
        exact Nat.le_trans q ((neighbors_nodup _ _ b).length_le_of_subset contained)
      have rightCut : CutCondition r A' B' := by
        intro S sd sA
        have combined : P++S ⊆ A := by
          intro x mem
          rcases List.mem_append.mp mem with hx | hx
          · exact sub hx
          · exact (mem_without.mp (sA hx)).1
        have q := cuts (P++S) (disjoint_concat pd sd sA) combined
        rw [List.length_append,neighbors_concat_length r P S B b,eq] at q
        exact Nat.le_of_add_le_add_left q
      have count := length_without a pd sub
      obtain ⟨lhs⟩ := ih P K (by omega) pd kd leftCut
      obtain ⟨rhs⟩ := ih A' B' (by change (without A P).length ≤ fuel; omega)
        (without_nodup a) (without_nodup b) rightCut
      exact ⟨join (fun _ h => ((mem_neighbors r).mp h).1) lhs rhs⟩
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A empty
      have sub : [x] ⊆ A := by
        intro z hz
        have eq : z=x := by simpa using hz
        exact eq.symm ▸ hx
      have positive := cuts [x] (by simp) sub
      have neNei : neighbors r [x] B ≠ [] := by
        intro eq
        simp [eq] at positive
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ neNei
      obtain ⟨hy,z,hz,rel⟩ := (mem_neighbors r).mp hy
      have zx : z=x := by simpa using hz
      subst z
      let A' := without A [x]
      let B' := without B [y]
      have count := length_without a (by simp : ([x] : List α).Nodup) sub
      have budget : A'.length ≤ fuel := by
        have eq : 1+A'.length = A.length := count
        omega
      have rest : CutCondition r A' B' := by
        intro S sd ss
        by_cases emptyS : S = []
        · simp [emptyS]
        have s0 := List.length_pos_iff.mpr emptyS
        have sLt : S.length < A.length := by
          have le := sd.length_le_of_subset ss
          change S.length ≤ (without A [x]).length at le
          have eq : 1+(without A [x]).length = A.length := count
          omega
        have sa : S ⊆ A := fun _ h => (mem_without.mp (ss h)).1
        have all := cuts S sd sa
        have strict : S.length < (neighbors r S B).length := by
          by_cases eq : (neighbors r S B).length = S.length
          · exact False.elim (tight ⟨S,sd,sa,s0,sLt,eq⟩)
          · omega
        have subset : neighbors r S B ⊆ y :: neighbors r S B' := by
          intro t ht
          obtain ⟨hB,z,hz,rel⟩ := (mem_neighbors r).mp ht
          by_cases eq : t=y
          · exact List.mem_cons.mpr (.inl eq)
          · refine List.mem_cons.mpr (.inr ((mem_neighbors r).mpr ⟨?_,z,hz,rel⟩))
            exact mem_without.mpr ⟨hB,by simpa using eq⟩
        have le := (neighbors_nodup r S b).length_le_of_subset subset
        simp only [List.length_cons] at le
        omega
      obtain ⟨rhs⟩ := ih A' B' budget (without_nodup a) (without_nodup b) rest
      have ysub : [y] ⊆ B := by
        intro t ht
        have eq : t=y := by simpa using ht
        exact eq.symm ▸ hy
      exact ⟨join ysub (singleton rel) rhs⟩

/-- Finite Hall with a literal legal injective selection as the result. -/
theorem solve (r : α → β → Prop) [DecidableRel r] {A : List α} {B : List β}
    (a : A.Nodup) (b : B.Nodup) (cuts : CutCondition r A B) :
    Nonempty (Selection r A B) :=
  solve_fuel r A.length A B (Nat.le_refl _) a b cuts

end BHPT.SmallCore.Hall
